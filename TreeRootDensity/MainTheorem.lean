import TreeRootDensity.GraphCounting
import TreeRootDensity.ComplexDensity

set_option autoImplicit false
open Filter Set Metric
open scoped Topology
namespace TreeRootDensityTheorem

open TreeDominationRootGraph

theorem complex_family_rootPoly (typ : Bool) {m ell M : ℕ} (hm : 0 < m)
    (hell : 0 < ell) (z : ℂ) :
    total (family typ m ell M) true z = TreeRootComplex.rootPoly typ m ell M z := by
  cases typ
  · rw [family_total_X hm hell]
    simp only [TreeRootComplex.rootPoly,TreeRootComplex.branchA,
      TreeRootComplex.branchB,Bool.false_eq_true,ite_false]
  · rw [family_total_U hm hell]
    simp only [TreeRootComplex.rootPoly,TreeRootComplex.branchA,
      TreeRootComplex.branchB,ite_true]

theorem explicitRoot_ne_zero {z : ℂ} (h : TreeRootComplex.ExplicitRoot z) : z ≠ 0 := by
  obtain ⟨typ,m,M,hm,hroot⟩ := h
  intro hz
  subst z
  cases typ <;> simp [TreeRootComplex.rootPoly,TreeRootComplex.branchA,TreeRootComplex.branchB] at hroot

def ComplexTreeDominationRoot (x : ℂ) : Prop :=
  ∃ (V : Type) (finite : Fintype V) (G : SimpleGraph V),
    G.IsTree ∧ @dominationValue ℂ inferInstance V finite G x = 0

theorem explicitRoot_reciprocal {z : ℂ} (h : TreeRootComplex.ExplicitRoot z) :
    ComplexTreeDominationRoot z⁻¹ := by
  have hn := explicitRoot_ne_zero h
  obtain ⟨typ,m,M,hm,hroot⟩ := h
  refine ⟨FamilyV typ m 1 M,inferInstance,(family typ m 1 M).graph,
    family_graph_isTree typ m 1 M,?_⟩
  rw [dominationValue_reciprocal _ (inv_ne_zero hn), inv_inv,
    complex_family_rootPoly typ hm Nat.one_pos, hroot, mul_zero]

theorem complexTreeDominationRoot_zero : ComplexTreeDominationRoot 0 := by
  refine ⟨PUnit,inferInstance,leaf.graph,leaf.isTree,?_⟩
  unfold dominationValue
  classical
  apply Finset.sum_eq_zero
  intro S _
  split
  · rename_i h
    obtain ⟨w,hw,_⟩ := h PUnit.unit
    exact zero_pow (Nat.ne_of_gt (Finset.card_pos.mpr ⟨w,hw⟩))
  · rfl

theorem complex_tree_domination_roots_dense : Dense {x : ℂ | ComplexTreeDominationRoot x} := by
  intro z
  by_cases hz : z = 0
  · subst z
    exact subset_closure complexTreeDominationRoot_zero
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hInv : ContinuousAt (fun v : ℂ => v⁻¹) z⁻¹ :=
      continuousAt_id.inv₀ (inv_ne_zero hz)
    obtain ⟨δ,hδ,hmap⟩ := Metric.continuousAt_iff.mp hInv ε hε
    obtain ⟨w,hw,hnear⟩ := Metric.mem_closure_iff.mp (TreeRootComplex.explicit_roots_dense z⁻¹) δ hδ
    refine ⟨w⁻¹, explicitRoot_reciprocal hw,?_⟩
    have hh := hmap (by rwa [dist_comm])
    simpa only [inv_inv,dist_comm] using hh

/-- Both density statements on actual finite simple trees. -/
theorem tree_domination_root_density :
    closure {x : ℝ | RealTreeDominationRoot x} = Set.Iic 0 ∧
    closure {x : ℂ | ComplexTreeDominationRoot x} = Set.univ :=
  ⟨real_tree_domination_root_closure, complex_tree_domination_roots_dense.closure_eq⟩

#print axioms complex_family_rootPoly
#print axioms explicitRoot_reciprocal
#print axioms complex_tree_domination_roots_dense
#print axioms tree_domination_root_density

end TreeRootDensityTheorem
