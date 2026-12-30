import TreeRootDensity.RealDensity
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
open scoped BigOperators

namespace TreeDominationRootGraph

universe u v

noncomputable section
local instance (priority := 10000) (α : Type u) : DecidableEq α := Classical.decEq α
attribute [local instance] Classical.propDecidable

/-- Every vertex except the root has one parent, at strictly smaller depth. -/
structure ParentTree (V : Type u) where
  root : V
  parent : V → Option V
  depth : V → ℕ
  parent_none : ∀ v, parent v = none ↔ v = root
  parent_lt : ∀ v w, parent v = some w → depth w < depth v

def ParentTree.graph {V : Type u} (T : ParentTree V) : SimpleGraph V where
  Adj v w := T.parent v = some w ∨ T.parent w = some v
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun v h => by
    rcases h with h | h <;> exact (Nat.lt_irrefl _ (T.parent_lt v v h))⟩

theorem ParentTree.reachesRoot {V : Type u} (T : ParentTree V) (v : V) :
    T.graph.Reachable v T.root := by
  induction hn : T.depth v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    cases hp : T.parent v with
    | none =>
      rw [(T.parent_none v).mp hp]
    | some w =>
      exact (SimpleGraph.Adj.reachable (G := T.graph) (Or.inl hp)).trans
        (ih (T.depth w) (by rw [← hn]; exact T.parent_lt v w hp) w rfl)

theorem ParentTree.connected {V : Type u} (T : ParentTree V) : T.graph.Connected := by
  have h : Nonempty V := ⟨T.root⟩
  exact ⟨fun v w => (T.reachesRoot v).trans (T.reachesRoot w).symm⟩

def leaf : ParentTree PUnit where
  root := PUnit.unit
  parent := fun _ => none
  depth := fun _ => 0
  parent_none := by intro v; cases v; simp
  parent_lt := by intro v w h; contradiction

/-- Attach the roots of the indexed family of disjoint trees to a fresh root. -/
def graft {I : Type u} {V : I → Type u} (T : ∀ i, ParentTree (V i)) :
    ParentTree (Option (Sigma V)) where
  root := none
  parent
    | none => none
    | some ⟨i,v⟩ => some ((T i).parent v |>.map (fun w => (⟨i,w⟩ : Sigma V)))
  depth
    | none => 0
    | some ⟨i,v⟩ => (T i).depth v + 1
  parent_none := by intro v; cases v <;> simp
  parent_lt := by
    intro v w h
    cases v with
    | none => contradiction
    | some v =>
      obtain ⟨i,v⟩ := v
      cases hp : (T i).parent v with
      | none =>
        simp [hp] at h
        subst w
        exact Nat.zero_lt_succ _
      | some x =>
        simp [hp] at h
        subst w
        exact Nat.succ_lt_succ ((T i).parent_lt v x hp)

variable {K : Type v} [Field K]

noncomputable def bitWeight (z : K) (b : Bool) : K := if b then z else 1

/-- True means omitted. p is the external parent's omission bit; true when
    the external parent is absent. -/
def rowOK {V : Type u} (T : ParentTree V) (p : Bool) (f : V → Bool) (v : V) : Prop :=
  f v = false ∨ (match T.parent v with
                  | none => p = false
                  | some w => f w = false) ∨
    ∃ w, T.parent w = some v ∧ f w = false

def valid {V : Type u} (T : ParentTree V) (p : Bool) (f : V → Bool) : Prop :=
  ∀ v, rowOK T p f v

noncomputable def weight {V : Type u} [Fintype V] (z : K) (f : V → Bool) : K :=
  ∏ v, bitWeight z (f v)

noncomputable def maskedWeight {V : Type u} [Fintype V] (T : ParentTree V) (p : Bool)
    (z : K) (f : V → Bool) : K := by
  exact if valid T p f then weight z f else 0

noncomputable def state {V : Type u} [Fintype V] (T : ParentTree V) (p s : Bool) (z : K) : K := by
  exact ∑ f : V → Bool, if f T.root = s then maskedWeight T p z f else 0

noncomputable def total {V : Type u} [Fintype V] (T : ParentTree V) (p : Bool) (z : K) : K :=
  state T p false z + state T p true z

def splitConfig {I : Type u} {V : I → Type u} :
    (Option (Sigma V) → Bool) ≃ Bool × (∀ i, V i → Bool) where
  toFun f := (f none, fun i v => f (some ⟨i,v⟩))
  invFun a := fun o => match o with
    | none => a.1
    | some ⟨i,v⟩ => a.2 i v
  left_inv f := by funext o; cases o <;> rfl
  right_inv a := by cases a; rfl

def joinConfig {I : Type u} {V : I → Type u} (s : Bool) (g : ∀ i, V i → Bool) :
    Option (Sigma V) → Bool := splitConfig.symm (s,g)

@[simp] theorem join_root {I : Type u} {V : I → Type u} (s : Bool) (g : ∀ i, V i → Bool) :
    joinConfig s g none = s := rfl

@[simp] theorem join_child {I : Type u} {V : I → Type u} (s : Bool) (g : ∀ i, V i → Bool)
    (i : I) (v : V i) : joinConfig s g (some ⟨i,v⟩) = g i v := rfl

theorem weight_join {I : Type u} {V : I → Type u} [Fintype I] [∀ i, Fintype (V i)]
    (s : Bool) (g : ∀ i, V i → Bool) (z : K) :
    weight z (joinConfig s g) = bitWeight z s * ∏ i, weight z (g i) := by
  unfold weight
  rw [Fintype.prod_option,Fintype.prod_sigma]
  rfl

theorem row_root_graft {I : Type u} {V : I → Type u} (T : ∀ i, ParentTree (V i))
    (p s : Bool) (g : ∀ i, V i → Bool) :
    rowOK (graft T) p (joinConfig s g) none ↔
      s = false ∨ p = false ∨ ∃ i, g i (T i).root = false := by
  unfold rowOK
  change s = false ∨ p = false ∨
    (∃ w : Option (Sigma V), (graft T).parent w = some none ∧ joinConfig s g w = false) ↔ _
  constructor
  · intro h
    rcases h with h | h | ⟨w,hw,hf⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · cases w with
      | none => contradiction
      | some a =>
        obtain ⟨i,v⟩ := a
        change some ((T i).parent v |>.map (fun x => (⟨i,x⟩ : Sigma V))) = some none at hw
        have hv : (T i).parent v = none := by
          cases hp : (T i).parent v <;> simp [hp] at hw ⊢
        have hr := ((T i).parent_none v).mp hv
        subst v
        exact Or.inr (Or.inr ⟨i,hf⟩)
  · intro h
    rcases h with h | h | ⟨i,hi⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨some ⟨i,(T i).root⟩,?_,hi⟩)
      change some ((T i).parent (T i).root |>.map (fun w => (⟨i,w⟩ : Sigma V))) = some none
      rw [((T i).parent_none _).mpr rfl]
      rfl

theorem row_child_graft {I : Type u} {V : I → Type u} (T : ∀ i, ParentTree (V i))
    (p s : Bool) (g : ∀ i, V i → Bool) (i : I) (v : V i) :
    rowOK (graft T) p (joinConfig s g) (some ⟨i,v⟩) ↔ rowOK (T i) s (g i) v := by
  have hchild : (∃ w, (graft T).parent w = some (some (⟨i,v⟩ : Sigma V)) ∧
      joinConfig s g w = false) ↔ (∃ w, (T i).parent w = some v ∧ g i w = false) := by
    constructor
    · rintro ⟨w,hw,hf⟩
      cases w with
      | none => contradiction
      | some a =>
        obtain ⟨j,w⟩ := a
        change some ((T j).parent w |>.map (fun x => (⟨j,x⟩ : Sigma V))) = some (some ⟨i,v⟩) at hw
        cases hj : (T j).parent w with
        | none => simp [hj] at hw
        | some x =>
          have heq : (⟨j,x⟩ : Sigma V) = ⟨i,v⟩ := by simpa [hj] using hw
          have hj' : j = i := congrArg Sigma.fst heq
          subst j
          have hx : x = v := by simpa using heq
          subst x
          exact ⟨w,hj,hf⟩
    · rintro ⟨w,hw,hf⟩
      refine ⟨some ⟨i,w⟩,?_,hf⟩
      change some ((T i).parent w |>.map (fun x => (⟨i,x⟩ : Sigma V))) = some (some ⟨i,v⟩)
      rw [hw]; rfl
  unfold rowOK
  cases hp : (T i).parent v <;> simp only [graft, hp, Option.map_none, Option.map_some, join_child, join_root] <;> exact or_congr_right (or_congr_right hchild)

theorem valid_graft {I : Type u} {V : I → Type u} (T : ∀ i, ParentTree (V i))
    (p s : Bool) (g : ∀ i, V i → Bool) :
    valid (graft T) p (joinConfig s g) ↔
      (s = false ∨ p = false ∨ ∃ i, g i (T i).root = false) ∧
        ∀ i, valid (T i) s (g i) := by
  constructor
  · intro h
    exact ⟨(row_root_graft T p s g).mp (h none),
      fun i v => (row_child_graft T p s g i v).mp (h (some ⟨i,v⟩))⟩
  · rintro ⟨hroot,hchildren⟩ v
    cases v with
    | none => exact (row_root_graft T p s g).mpr hroot
    | some a => exact (row_child_graft T p s g a.1 a.2).mpr (hchildren a.1 a.2)


theorem total_eq_sum {V : Type u} [Fintype V] (T : ParentTree V) (p : Bool) (z : K) :
    total T p z = ∑ f : V → Bool, maskedWeight T p z f := by
  unfold total state
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  cases hf : f T.root <;> simp [hf]

theorem sum_pi_prod {I : Type u} {A : I → Type u} [Fintype I] [∀ i, Fintype (A i)]
    (g : ∀ i, A i → K) :
    (∑ a : ∀ i, A i, ∏ i, g i (a i)) = ∏ i, ∑ a : A i, g i a := by
  rw [Finset.prod_univ_sum (fun _ => Finset.univ) g,Fintype.piFinset_univ]

theorem maskedWeight_join {I : Type u} {V : I → Type u} [Fintype I] [∀ i, Fintype (V i)]
    (T : ∀ i, ParentTree (V i)) (p s : Bool) (g : ∀ i, V i → Bool) (z : K) :
    maskedWeight (graft T) p z (joinConfig s g) =
      if s = false ∨ p = false ∨ ∃ i, g i (T i).root = false
      then bitWeight z s * ∏ i, maskedWeight (T i) s z (g i)
      else 0 := by
  rw [maskedWeight, if_congr (valid_graft T p s g) (by rfl) (by rfl), weight_join]
  split
  · rename_i h
    have hroot := h.1
    rw [if_pos hroot]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact (if_pos (h.2 i)).symm
  · rename_i h
    by_cases hroot : s = false ∨ p = false ∨ ∃ i, g i (T i).root = false
    · rw [if_pos hroot]
      have hnot : ¬ ∀ i, valid (T i) s (g i) := fun H => h ⟨hroot,H⟩
      push_neg at hnot
      obtain ⟨i,hi⟩ := hnot
      have he : maskedWeight (T i) s z (g i) = 0 := if_neg hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) he,mul_zero]
    · rw [if_neg hroot]

theorem state_graft_sum {I : Type u} {V : I → Type u} [Fintype I] [∀ i, Fintype (V i)]
    (T : ∀ i, ParentTree (V i)) (p s : Bool) (z : K) :
    state (graft T) p s z =
      ∑ g : ∀ i, V i → Bool,
        if s = false ∨ p = false ∨ ∃ i, g i (T i).root = false
          then bitWeight z s * ∏ i, maskedWeight (T i) s z (g i)
          else 0 := by
  unfold state
  rw [← splitConfig.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  change ((∑ g : ∀ i, V i → Bool, if true = s then maskedWeight (graft T) p z (joinConfig true g) else 0) +
      (∑ g : ∀ i, V i → Bool, if false = s then maskedWeight (graft T) p z (joinConfig false g) else 0)) = _
  cases s <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false,
    Finset.sum_const_zero, zero_add, add_zero] <;>
    apply Finset.sum_congr rfl <;> intro g _ <;>
    first | simpa only [Bool.false_eq_true, Bool.true_eq_false] using maskedWeight_join T p false g z | simpa only [Bool.false_eq_true, Bool.true_eq_false] using maskedWeight_join T p true g z

theorem state_graft_selected {I : Type u} {V : I → Type u} [Fintype I] [∀ i, Fintype (V i)]
    (T : ∀ i, ParentTree (V i)) (p : Bool) (z : K) :
    state (graft T) p false z = ∏ i, total (T i) false z := by
  rw [state_graft_sum]
  simp only [true_or, if_true, bitWeight, Bool.false_eq_true, if_false, one_mul]
  rw [sum_pi_prod]
  simp only [total_eq_sum]

theorem state_graft_omitted_parent_selected {I : Type u} {V : I → Type u}
    [Fintype I] [∀ i, Fintype (V i)] (T : ∀ i, ParentTree (V i)) (z : K) :
    state (graft T) false true z = z * ∏ i, total (T i) true z := by
  rw [state_graft_sum]
  simp only [Bool.true_eq_false, false_or, true_or, if_true, bitWeight]
  rw [← Finset.mul_sum, sum_pi_prod]
  simp only [total_eq_sum]

theorem state_graft_omitted_parent_omitted {I : Type u} {V : I → Type u}
    [Fintype I] [∀ i, Fintype (V i)] (T : ∀ i, ParentTree (V i)) (z : K) :
    state (graft T) true true z =
      z * ((∏ i, total (T i) true z) - ∏ i, state (T i) true true z) := by
  rw [state_graft_sum]
  simp only [Bool.true_eq_false, false_or, bitWeight, if_true]
  conv_rhs =>
    rw [show (∏ i, total (T i) true z) =
      ∑ g : ∀ i, V i → Bool, ∏ i, maskedWeight (T i) true z (g i) by
        simp only [total_eq_sum]; exact (sum_pi_prod _).symm]
    rw [show (∏ i, state (T i) true true z) =
      ∑ g : ∀ i, V i → Bool, ∏ i, (if g i (T i).root = true then maskedWeight (T i) true z (g i) else 0) by
        unfold state; exact (sum_pi_prod _).symm]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  by_cases h : ∃ i, g i (T i).root = false
  · rw [if_pos h]
    obtain ⟨i,hi⟩ := h
    have hzero : (if g i (T i).root = true then maskedWeight (T i) true z (g i) else 0) = 0 := by simp [hi]
    have hzprod : (∏ j, if g j (T j).root = true then maskedWeight (T j) true z (g j) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [hzprod, sub_zero]
  · rw [if_neg h]
    have hall : ∀ i, g i (T i).root = true := by
      intro i
      cases hh : g i (T i).root
      · exact False.elim (h ⟨i,hh⟩)
      · rfl
    simp only [hall, if_true, sub_self,mul_zero]


/-- The actual graph of a parent tree is connected and has one edge for
    every nonroot vertex; decreasing depth prevents reversed duplicate edges. -/
def parentOfNe {V : Type u} (T : ParentTree V) (v : {v : V // v ≠ T.root}) : V :=
  (T.parent v).get (Option.isSome_iff_ne_none.mpr (fun h => v.property ((T.parent_none _).mp h)))

theorem parentOfNe_spec {V : Type u} (T : ParentTree V) (v : {v : V // v ≠ T.root}) :
    T.parent v = some (parentOfNe T v) :=
  (Option.some_get _).symm

def edgeOf {V : Type u} (T : ParentTree V) (v : {v : V // v ≠ T.root}) :
    T.graph.edgeSet :=
  ⟨s(v.val,parentOfNe T v), (SimpleGraph.mem_edgeSet _).mpr (Or.inl (parentOfNe_spec T v))⟩

theorem edgeOf_injective {V : Type u} (T : ParentTree V) :
    Function.Injective (edgeOf T) := by
  intro v w h
  have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
  rcases h' with ⟨h1,_⟩ | ⟨h1,h2⟩
  · exact Subtype.ext h1
  · have hv : T.depth (parentOfNe T v) < T.depth v := T.parent_lt _ _ (parentOfNe_spec T v)
    have hw : T.depth (parentOfNe T w) < T.depth w := T.parent_lt _ _ (parentOfNe_spec T w)
    rw [h2] at hv
    rw [← h1] at hw
    exact False.elim (Nat.lt_asymm hv hw)

theorem edgeOf_surjective {V : Type u} (T : ParentTree V) :
    Function.Surjective (edgeOf T) := by
  rintro ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ v w =>
    have ha : T.parent v = some w ∨ T.parent w = some v := (SimpleGraph.mem_edgeSet _).mp he
    rcases ha with hp | hp
    · have hv : v ≠ T.root := fun h => by
        have hn := (T.parent_none v).mpr h
        rw [hp] at hn
        contradiction
      refine ⟨⟨v,hv⟩,Subtype.ext ?_⟩
      have hw : parentOfNe T ⟨v,hv⟩ = w :=
        Option.some.inj ((parentOfNe_spec T ⟨v,hv⟩).symm.trans hp)
      change s(v,parentOfNe T ⟨v,hv⟩) = s(v,w)
      rw [hw]
    · have hw : w ≠ T.root := fun h => by
        have hn := (T.parent_none w).mpr h
        rw [hp] at hn
        contradiction
      refine ⟨⟨w,hw⟩,Subtype.ext ?_⟩
      have hv : parentOfNe T ⟨w,hw⟩ = v :=
        Option.some.inj ((parentOfNe_spec T ⟨w,hw⟩).symm.trans hp)
      change s(w,parentOfNe T ⟨w,hw⟩) = s(v,w)
      rw [hv]
      exact Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)

noncomputable def edgeEquiv {V : Type u} (T : ParentTree V) :
    {v : V // v ≠ T.root} ≃ T.graph.edgeSet :=
  Equiv.ofBijective (edgeOf T) ⟨edgeOf_injective T,edgeOf_surjective T⟩

theorem ParentTree.isTree {V : Type u} [Fintype V] (T : ParentTree V) :
    T.graph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨T.connected,?_⟩
  rw [← Nat.card_congr (edgeEquiv T)]
  let e : V ≃ Option {v : V // v ≠ T.root} := {
    toFun v := if h : v = T.root then none else some ⟨v,h⟩
    invFun v := v.elim T.root Subtype.val
    left_inv v := by by_cases h : v = T.root <;> simp [h]
    right_inv v := by
      cases v with
      | none => simp
      | some v => simp [v.property] }
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card,Fintype.card_option]

/-- Closed-neighbourhood definition of domination, on an actual
    Mathlib simple graph and a finite vertex subset. -/
def Dominates {V : Type u} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ w ∈ S, v = w ∨ G.Adj v w

def selected {V : Type u} [Fintype V] (f : V → Bool) : Finset V :=
  Finset.univ.filter (fun v => f v = false)

theorem mem_selected {V : Type u} [Fintype V] (f : V → Bool) (v : V) :
    v ∈ selected f ↔ f v = false := by simp [selected]

theorem rowOK_iff_dominated {V : Type u} [Fintype V] (T : ParentTree V)
    (f : V → Bool) (v : V) :
    rowOK T true f v ↔ ∃ w ∈ selected f, v = w ∨ T.graph.Adj v w := by
  unfold rowOK
  constructor
  · intro h
    rcases h with hs | hp | ⟨w,hw,hf⟩
    · exact ⟨v,(mem_selected f v).mpr hs,Or.inl rfl⟩
    · cases hpar : T.parent v with
      | none => simp [hpar] at hp
      | some w =>
        have hf : f w = false := by simpa [hpar] using hp
        exact ⟨w,(mem_selected f w).mpr hf,Or.inr (Or.inl hpar)⟩
    · exact ⟨w,(mem_selected f w).mpr hf,Or.inr (Or.inr hw)⟩
  · rintro ⟨w,hw,h⟩
    have hf := (mem_selected f w).mp hw
    rcases h with he | hp
    · subst w; exact Or.inl hf
    · rcases hp with hp | hp
      · exact Or.inr (Or.inl (by rw [hp]; exact hf))
      · exact Or.inr (Or.inr ⟨w,hp,hf⟩)

theorem valid_iff_dominates {V : Type u} [Fintype V] (T : ParentTree V) (f : V → Bool) :
    valid T true f ↔ Dominates T.graph (selected f) := by
  exact forall_congr' (rowOK_iff_dominated T f)


theorem state_leaf (p s : Bool) (z : K) :
    state leaf p s z = if s = false then 1 else if p = false then z else 0 := by
  unfold state
  rw [← (Equiv.punitArrowEquiv Bool).symm.sum_comp, Fintype.sum_bool]
  cases p <;> cases s <;>
    simp [Equiv.punitArrowEquiv,leaf,maskedWeight,valid,rowOK,weight,bitWeight]

theorem total_leaf (p : Bool) (z : K) :
    total leaf p z = if p = false then 1+z else 1 := by
  unfold total
  rw [state_leaf,state_leaf]
  cases p <;> simp

abbrev StarV (m : ℕ) := Option (Σ _ : Fin m, PUnit)
def star (m : ℕ) : ParentTree (StarV m) := graft (fun _ : Fin m => leaf)

abbrev ExtendV (V : Type u) := Option (Σ _ : PUnit.{u+1}, V)
def extend {V : Type u} (T : ParentTree V) : ParentTree (ExtendV V) :=
  graft (fun _ : PUnit => T)

theorem star_selected (m : ℕ) (p : Bool) (z : K) :
    state (star m) p false z = (1+z)^m := by
  unfold star
  rw [state_graft_selected]
  simp [total_leaf, Finset.prod_const]

theorem star_omitted_parent_selected (m : ℕ) (z : K) :
    state (star m) false true z = z := by
  unfold star
  rw [state_graft_omitted_parent_selected]
  simp [total_leaf]

theorem star_omitted_parent_omitted {m : ℕ} (hm : 0 < m) (z : K) :
    state (star m) true true z = z := by
  unfold star
  rw [state_graft_omitted_parent_omitted]
  simp [total_leaf,state_leaf, Finset.prod_const,zero_pow (Nat.ne_of_gt hm)]

theorem star_total {m : ℕ} (hm : 0 < m) (p : Bool) (z : K) :
    total (star m) p z = (1+z)^m+z := by
  unfold total
  rw [star_selected]
  cases p
  · rw [star_omitted_parent_selected]
  · rw [star_omitted_parent_omitted hm]

theorem extend_selected {V : Type u} [Fintype V] (T : ParentTree V) (p : Bool) (z : K) :
    state (extend T) p false z = total T false z := by
  unfold extend
  rw [state_graft_selected]
  simp [Fintype.prod_unique]

theorem extend_omitted_parent_selected {V : Type u} [Fintype V] (T : ParentTree V) (z : K) :
    state (extend T) false true z = z * total T true z := by
  unfold extend
  rw [state_graft_omitted_parent_selected]
  simp [Fintype.prod_unique]

theorem extend_omitted_parent_omitted {V : Type u} [Fintype V] (T : ParentTree V) (z : K) :
    state (extend T) true true z = z * state T true false z := by
  unfold extend
  rw [state_graft_omitted_parent_omitted]
  simp [Fintype.prod_unique,total]

abbrev UV (m : ℕ) := ExtendV (StarV m)
def uBranch (m : ℕ) : ParentTree (UV m) := extend (star m)
abbrev XV (m : ℕ) := ExtendV (UV m)
def xBranch (m : ℕ) : ParentTree (XV m) := extend (uBranch m)

theorem u_selected {m : ℕ} (hm : 0 < m) (p : Bool) (z : K) :
    state (uBranch m) p false z = (1+z)^m+z := by
  unfold uBranch
  rw [extend_selected,star_total hm]

theorem u_total_parent_selected {m : ℕ} (hm : 0 < m) (z : K) :
    total (uBranch m) false z = (1+z)*((1+z)^m+z) := by
  unfold total uBranch
  rw [extend_selected,extend_omitted_parent_selected,star_total hm,star_total hm]
  ring

theorem u_total_parent_omitted {m : ℕ} (hm : 0 < m) (z : K) :
    total (uBranch m) true z = (1+z)*((1+z)^m+z)-z^2 := by
  unfold total uBranch
  rw [extend_selected,extend_omitted_parent_omitted,star_total hm,star_selected]
  ring

theorem x_total_parent_selected {m : ℕ} (hm : 0 < m) (z : K) :
    total (xBranch m) false z = (1+z)^2*(1+z)^m+z*(1+2*z) := by
  unfold total xBranch
  rw [extend_selected,extend_omitted_parent_selected,u_total_parent_selected hm,u_total_parent_omitted hm]
  ring

theorem x_total_parent_omitted {m : ℕ} (hm : 0 < m) (z : K) :
    total (xBranch m) true z = (1+z)^2*(1+z)^m+z*(1+2*z)-z^2*(1+z)^m := by
  unfold total xBranch
  rw [extend_selected,extend_omitted_parent_omitted,u_total_parent_selected hm,u_selected hm]
  ring

def BranchV (typ : Bool) (m : ℕ) : Type :=
  match typ with
  | true => UV m
  | false => XV m

instance branchFintype (typ : Bool) (m : ℕ) : Fintype (BranchV typ m) := by
  cases typ <;> unfold BranchV <;> infer_instance

def branch (typ : Bool) (m : ℕ) : ParentTree (BranchV typ m) := by
  cases typ
  · exact xBranch m
  · exact uBranch m

def FamilyChildV (typ : Bool) (m ell M : ℕ) : Fin ell ⊕ Fin M → Type
  | Sum.inl _ => PUnit
  | Sum.inr _ => BranchV typ m

instance familyChildFintype (typ : Bool) (m ell M : ℕ) (i : Fin ell ⊕ Fin M) :
    Fintype (FamilyChildV typ m ell M i) := by
  cases i <;> unfold FamilyChildV <;> infer_instance

def familyChild (typ : Bool) (m ell M : ℕ) (i : Fin ell ⊕ Fin M) :
    ParentTree (FamilyChildV typ m ell M i) := by
  cases i with
  | inl _ => exact leaf
  | inr _ => exact branch typ m

abbrev FamilyV (typ : Bool) (m ell M : ℕ) :=
  Option (Sigma (FamilyChildV typ m ell M))

def family (typ : Bool) (m ell M : ℕ) : ParentTree (FamilyV typ m ell M) :=
  graft (familyChild typ m ell M)

theorem family_total (typ : Bool) (m ell M : ℕ) (hell : 0 < ell) (z : K) :
    total (family typ m ell M) true z =
      (1+z)^ell*(total (branch typ m) false z)^M + z*(total (branch typ m) true z)^M := by
  unfold total family
  rw [state_graft_selected,state_graft_omitted_parent_omitted]
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type]
  change ((∏ _ : Fin ell, total leaf false z) * ∏ _ : Fin M, total (branch typ m) false z) +
    z * (((∏ _ : Fin ell, total leaf true z) * ∏ _ : Fin M, total (branch typ m) true z) -
          ((∏ _ : Fin ell, state leaf true true z) * ∏ _ : Fin M, state (branch typ m) true true z)) = _
  rw [total_leaf,total_leaf,state_leaf]
  simp [Finset.prod_const,zero_pow (Nat.ne_of_gt hell)]
  rfl

theorem family_total_U {m ell M : ℕ} (hm : 0 < m) (hell : 0 < ell) (z : K) :
    total (family true m ell M) true z =
      (1+z)^ell*((1+z)*((1+z)^m+z))^M +
      z*((1+z)*((1+z)^m+z)-z^2)^M := by
  rw [family_total true m ell M hell]
  change (1+z)^ell*(total (uBranch m) false z)^M+z*(total (uBranch m) true z)^M = _
  rw [u_total_parent_selected hm,u_total_parent_omitted hm]

theorem family_total_X {m ell M : ℕ} (hm : 0 < m) (hell : 0 < ell) (z : K) :
    total (family false m ell M) true z =
      (1+z)^ell*((1+z)^2*(1+z)^m+z*(1+2*z))^M +
      z*((1+z)^2*(1+z)^m+z*(1+2*z)-z^2*(1+z)^m)^M := by
  rw [family_total false m ell M hell]
  change (1+z)^ell*(total (xBranch m) false z)^M+z*(total (xBranch m) true z)^M = _
  rw [x_total_parent_selected hm,x_total_parent_omitted hm]


/-- The usual domination polynomial, as an evaluable finite sum over
    all subsets of the graph's vertex type. -/
noncomputable def dominationValue {V : Type u} [Fintype V] (G : SimpleGraph V) (x : K) : K :=
  ∑ S : Finset V, if Dominates G S then x^S.card else 0

noncomputable def selectedEquiv {V : Type u} [Fintype V] : (V → Bool) ≃ Finset V where
  toFun := selected
  invFun S := fun v => if v ∈ S then false else true
  left_inv f := by
    funext v
    cases h : f v <;> simp [mem_selected,h]
  right_inv S := by
    ext v
    simp only [mem_selected]
    by_cases h : v ∈ S <;> simp [h]

def omitted {V : Type u} [Fintype V] (f : V → Bool) : Finset V :=
  Finset.univ.filter (fun v => f v = true)

theorem weight_eq_pow {V : Type u} [Fintype V] (f : V → Bool) (z : K) :
    weight z f = z^(omitted f).card := by
  unfold weight bitWeight omitted
  simp only [Finset.prod_ite,Finset.prod_const,one_pow,mul_one]

theorem card_partition {V : Type u} [Fintype V] (f : V → Bool) :
    (selected f).card + (omitted f).card = Fintype.card V := by
  have h := Finset.card_filter_add_card_filter_not (fun v : V => f v = false) (s := Finset.univ)
  have hn : (Finset.univ.filter (fun v : V => ¬f v = false)) = omitted f := by
    unfold omitted
    apply Finset.filter_congr
    intro v _
    cases f v <;> simp
  rw [hn] at h
  exact h

theorem weight_reciprocal {V : Type u} [Fintype V] (f : V → Bool) {x : K} (hx : x ≠ 0) :
    x^(Fintype.card V)*weight x⁻¹ f = x^(selected f).card := by
  rw [weight_eq_pow, ← card_partition f, pow_add, inv_pow, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hx),mul_one]

theorem dominationValue_reciprocal {V : Type u} [Fintype V] (T : ParentTree V)
    {x : K} (hx : x ≠ 0) :
    dominationValue T.graph x = x^(Fintype.card V)*total T true x⁻¹ := by
  unfold dominationValue
  rw [total_eq_sum, Finset.mul_sum, ← (selectedEquiv (V := V)).sum_comp]
  apply Finset.sum_congr rfl
  intro f _
  change (if Dominates T.graph (selected f) then x^(selected f).card else 0) =
    x^Fintype.card V * maskedWeight T true x⁻¹ f
  rw [← valid_iff_dominates T f]
  unfold maskedWeight
  split <;> simp [weight_reciprocal f hx]

theorem family_graph_isTree (typ : Bool) (m ell M : ℕ) :
    (family typ m ell M).graph.IsTree :=
  (family typ m ell M).isTree

theorem dominationValue_pos {V : Type u} [Fintype V] (G : SimpleGraph V) {x : ℝ} (hx : 0 < x) :
    0 < dominationValue G x := by
  unfold dominationValue
  apply Finset.sum_pos'
  · intro S _
    split
    · exact (pow_pos hx _).le
    · exact le_rfl
  · refine ⟨Finset.univ,Finset.mem_univ _,?_⟩
    have hd : Dominates G Finset.univ := by intro v; exact ⟨v, Finset.mem_univ _,Or.inl rfl⟩
    rw [ite_eq_left hd]
    exact pow_pos hx _

theorem dominationValue_zero {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    dominationValue G (0 : ℝ) = 0 := by
  unfold dominationValue
  apply Finset.sum_eq_zero
  intro S _
  split
  · rename_i h
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    obtain ⟨w,hw,_⟩ := h v
    exact zero_pow (Nat.ne_of_gt (Finset.card_pos.mpr ⟨w,hw⟩))
  · rfl

#print axioms ParentTree.isTree
#print axioms state_graft_selected
#print axioms state_graft_omitted_parent_selected
#print axioms state_graft_omitted_parent_omitted
#print axioms family_total_U
#print axioms family_total_X
#print axioms dominationValue_reciprocal
#print axioms dominationValue_zero
#print axioms dominationValue_pos


theorem family_rootPoly (typ : Bool) {m ell M : ℕ} (hm : 0 < m)
    (hell : 0 < ell) (z : ℝ) :
    total (family typ m ell M) true z =
      TreeDominationRootDensity.rootPoly typ m ell M z := by
  cases typ
  · rw [family_total_X hm hell]
    simp only [TreeDominationRootDensity.rootPoly, TreeDominationRootDensity.branchA,
      TreeDominationRootDensity.branchB, Bool.false_eq_true, ite_false]
  · rw [family_total_U hm hell]
    simp only [TreeDominationRootDensity.rootPoly, TreeDominationRootDensity.branchA,
      TreeDominationRootDensity.branchB, ite_true]

/-- Real domination roots of actual finite Mathlib trees. The finite
    vertex type and the graph are existential, not supplied as assumptions. -/
def RealTreeDominationRoot (x : ℝ) : Prop :=
  ∃ (V : Type) (finite : Fintype V) (G : SimpleGraph V),
    G.IsTree ∧ @dominationValue ℝ inferInstance V finite G x = 0

theorem real_tree_domination_roots_approx {x₀ : ℝ} (hx₀ : x₀ < 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℝ, x < 0 ∧ |x-x₀| < ε ∧ RealTreeDominationRoot x := by
  obtain ⟨typ,m,ell,M,hm,hell,x,hx,hnear,hroot⟩ :=
    TreeDominationRootDensity.reciprocal_root_family_dense_real hx₀ ε hε
  refine ⟨x,hx,hnear,FamilyV typ m ell M,inferInstance,(family typ m ell M).graph,
    family_graph_isTree typ m ell M,?_⟩
  rw [dominationValue_reciprocal _ (ne_of_lt hx), family_rootPoly typ hm hell, hroot,mul_zero]

theorem real_tree_domination_root_zero : RealTreeDominationRoot 0 := by
  refine ⟨PUnit,inferInstance,leaf.graph,leaf.isTree,?_⟩
  exact dominationValue_zero leaf.graph

theorem real_tree_domination_root_nonpos {x : ℝ} (hx : RealTreeDominationRoot x) : x ≤ 0 := by
  obtain ⟨V,finite,G,ht,hroot⟩ := hx
  by_contra! hp
  have hpos := @dominationValue_pos V finite G x hp
  rw [hroot] at hpos
  exact (lt_irrefl _ hpos)

/-- Exact topological closure of the real domination roots of trees. -/
theorem real_tree_domination_root_closure :
    closure {x : ℝ | RealTreeDominationRoot x} = Set.Iic 0 := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ h => real_tree_domination_root_nonpos h) isClosed_Iic
  · intro x hx
    change x ≤ 0 at hx
    rcases lt_or_eq_of_le hx with hneg | hzero
    · apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨y,hy,hnear,hroot⟩ := real_tree_domination_roots_approx hneg ε hε
      refine ⟨y,hroot,?_⟩
      rwa [dist_comm,Real.dist_eq]
    · subst x
      exact subset_closure real_tree_domination_root_zero

#print axioms family_rootPoly
#print axioms real_tree_domination_roots_approx
#print axioms real_tree_domination_root_closure

end
end TreeDominationRootGraph
