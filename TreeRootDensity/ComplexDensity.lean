import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open Filter Set Metric Asymptotics
open scoped Topology
namespace TreeRootComplex

universe u

theorem cast_inv_tendsto {α : Type u} {l : Filter α} {m : α → ℕ}
    (hm : Tendsto m l atTop) : Tendsto (fun x => ((m x : ℂ))⁻¹) l (𝓝 0) := by
  have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm)).ofReal
  simpa only [Function.comp_apply, Complex.ofReal_zero, Complex.ofReal_inv, Complex.ofReal_natCast] using h

/-- Arbitrary-index exponential limit, including variable exponents and joint filters. -/
theorem pow_exp_limit {α : Type u} {l : Filter α} {m : α → ℕ} {g : α → ℂ} {t : ℂ}
    (hm : Tendsto m l atTop)
    (hg : Tendsto (fun x => (m x : ℂ) * g x) l (𝓝 t)) :
    Tendsto (fun x => (1+g x) ^ m x) l (𝓝 (Complex.exp t)) := by
  have hinv := cast_inv_tendsto hm
  have hg0 : Tendsto g l (𝓝 0) := by
    have h := hg.mul hinv
    apply (show Tendsto (fun x => ((m x : ℂ)*g x)*(m x : ℂ)⁻¹) l (𝓝 0) by simpa using h).congr'
    filter_upwards [hm.eventually (eventually_ne_atTop 0)] with x hx
    field_simp [Nat.cast_ne_zero.mpr hx]
  have hlog : Tendsto (fun x => (m x : ℂ) * Complex.log (1+g x)) l (𝓝 t) := by
    apply hg.congr_dist
    refine IsBigO.trans_tendsto ?_ hinv
    simp_rw [dist_comm (_ * g _), dist_eq_norm, ← mul_sub, isBigO_norm_left]
    calc
      _ =O[l] fun x => (m x : ℂ)*g x^2 :=
        (isBigO_refl _ _).mul (Complex.log_sub_self_isBigO.comp_tendsto hg0)
      _ =ᶠ[l] fun x => ((m x : ℂ)*g x)^2 * (m x : ℂ)⁻¹ := by
        filter_upwards [hm.eventually (eventually_ne_atTop 0)] with x hx
        field_simp [Nat.cast_ne_zero.mpr hx] <;> ring
      _ =O[l] _ := by
        simpa using (isBigO_const_of_tendsto hg (one_ne_zero (α := ℂ))).pow 2 |>.mul (isBigO_refl _ _)
  apply ((Complex.continuous_exp.tendsto _).comp hlog).congr'
  filter_upwards [hg0.eventually_ne (show (0:ℂ) ≠ -1 by norm_num)] with x hh
  change Complex.exp ((m x : ℂ)*Complex.log (1+g x)) = _
  rw [Complex.exp_natCast_mul, Complex.exp_log]
  intro h
  exact hh (by linear_combination h)

def branchA (typ : Bool) (m : ℕ) (z : ℂ) : ℂ :=
  if typ then (1+z)*((1+z)^m+z) else (1+z)^2*(1+z)^m+z*(1+2*z)
def branchB (typ : Bool) (m : ℕ) (z : ℂ) : ℂ :=
  if typ then branchA typ m z-z^2 else branchA typ m z-z^2*(1+z)^m
noncomputable def hazard (typ : Bool) (m : ℕ) (z : ℂ) : ℂ :=
  if typ then z^2 / branchA typ m z else z^2*(1+z)^m / branchA typ m z
noncomputable def beta (z : ℂ) : ℂ := z/(1+z)
noncomputable def rootFactor (typ : Bool) (m M : ℕ) (z : ℂ) : ℂ :=
  1+beta z*(1-hazard typ m z)^M

noncomputable def rootPoly (typ : Bool) (m ell M : ℕ) (z : ℂ) : ℂ :=
  (1+z)^ell * (branchA typ m z)^M + z*(branchB typ m z)^M

theorem rootPoly_factor (typ : Bool) (m M : ℕ) (z : ℂ)
    (hA : branchA typ m z ≠ 0) (hz : 1+z ≠ 0) :
    rootPoly typ m 1 M z = (1+z)*(branchA typ m z)^M * rootFactor typ m M z := by
  have hratio : branchA typ m z*(1-hazard typ m z) = branchB typ m z := by
    cases typ <;> simp only [branchB,hazard, Bool.false_eq_true,ite_false,ite_true] <;>
      field_simp <;> ring
  unfold rootPoly rootFactor beta
  rw [pow_one, ← hratio, mul_pow]
  field_simp [hz]

noncomputable def scaled (z : ℂ) (m : ℕ) (w : ℂ) : ℂ := z+w/(m:ℂ)

theorem scaled_limit {α : Type u} {l : Filter α} {m : α → ℕ} {w : α → ℂ}
    {z w₀ : ℂ} (hm : Tendsto m l atTop) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun x => scaled z (m x) (w x)) l (𝓝 z) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : α => z) l (𝓝 z)).add (hw.mul (cast_inv_tendsto hm))
  simpa only [scaled,div_eq_mul_inv,mul_zero,add_zero] using h

theorem scaled_power_ratio {α : Type u} {l : Filter α} {m : α → ℕ} {w : α → ℂ}
    {z w₀ : ℂ} (hz : 1+z ≠ 0) (hm : Tendsto m l atTop) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun x => ((1+scaled z (m x) (w x))/(1+z))^m x) l
      (𝓝 (Complex.exp (w₀/(1+z)))) := by
  have h : Tendsto (fun x => (m x : ℂ) * (w x/((m x : ℂ)*(1+z)))) l (𝓝 (w₀/(1+z))) := by
    apply (hw.div_const (1+z)).congr'
    filter_upwards [hm.eventually (eventually_ne_atTop 0)] with x hx
    field_simp [Nat.cast_ne_zero.mpr hx,hz]
  apply (pow_exp_limit hm h).congr'
  filter_upwards [hm.eventually (eventually_ne_atTop 0)] with x hx
  congr 1
  unfold scaled
  field_simp [Nat.cast_ne_zero.mpr hx,hz] <;> ring


noncomputable def scale (typ : Bool) (m : ℕ) (z : ℂ) : ℂ :=
  if typ then ((1+z)⁻¹)^m else (1+z)^m

noncomputable def ratioLimit (typ : Bool) (z w : ℂ) : ℂ :=
  if typ then (Complex.exp (w/(1+z)))⁻¹ else Complex.exp (w/(1+z))

noncomputable def denom (typ : Bool) (m : ℕ) (z : ℂ) : ℂ :=
  if typ then (1+z)*(1+z*scale typ m z)
  else (1+z)^2*scale typ m z+z*(1+2*z)

def limitDenom (typ : Bool) (z : ℂ) : ℂ := if typ then 1+z else z*(1+2*z)

noncomputable def coeff (typ : Bool) (m : ℕ) (z : ℂ) : ℂ := z^2/denom typ m z
noncomputable def limitCoeff (typ : Bool) (z : ℂ) : ℂ := z^2/limitDenom typ z

def Good (typ : Bool) (z : ℂ) : Prop :=
  if typ then 1 < ‖1+z‖ else ‖1+z‖ < 1

theorem scale_ne_zero (typ : Bool) (m : ℕ) {z : ℂ} (hz : 1+z ≠ 0) :
    scale typ m z ≠ 0 := by
  cases typ <;> simp [scale,pow_ne_zero,hz]

theorem denom_ne_implies_branchA_ne (typ : Bool) (m : ℕ) (z : ℂ)
    (hs : 1+z ≠ 0) (hd : denom typ m z ≠ 0) : branchA typ m z ≠ 0 := by
  cases typ
  · simpa [denom,branchA,scale] using hd
  · have he : denom true m z = branchA true m z * scale true m z := by
      simp only [denom,branchA,scale,ite_true,inv_pow]
      field_simp [pow_ne_zero m hs] <;> ring
    intro h
    exact hd (by rw [he,h,zero_mul])

theorem hazard_factor (typ : Bool) (m : ℕ) (z : ℂ) (hs : 1+z ≠ 0)
    (hd : denom typ m z ≠ 0) :
    hazard typ m z = coeff typ m z * scale typ m z := by
  have hA := denom_ne_implies_branchA_ne typ m z hs hd
  cases typ
  · simp only [hazard,coeff,scale,denom,branchA,Bool.false_eq_true,ite_false] at *
    field_simp <;> ring
  · have he : denom true m z = branchA true m z * scale true m z := by
      simp only [denom,branchA,scale,ite_true,inv_pow]
      field_simp [pow_ne_zero m hs] <;> ring
    rw [coeff,he]
    simp only [hazard,ite_true]
    field_simp [scale_ne_zero true m hs] <;> ring

theorem scale_ratio_limit (typ : Bool) {α : Type u} {l : Filter α}
    {m : α → ℕ} {w : α → ℂ} {z w₀ : ℂ}
    (hz : 1+z ≠ 0) (hm : Tendsto m l atTop) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun x => scale typ (m x) (scaled z (m x) (w x))/scale typ (m x) z) l
      (𝓝 (ratioLimit typ z w₀)) := by
  cases typ
  · simpa only [scale,ratioLimit,Bool.false_eq_true,ite_false,div_pow] using
      scaled_power_ratio hz hm hw
  · have hp := (scaled_power_ratio hz hm hw).inv₀ (Complex.exp_ne_zero _)
    unfold ratioLimit
    simp only [ite_true]
    apply hp.congr'
    filter_upwards [((scaled_limit (z := z) hm hw).const_add 1).eventually_ne hz] with x hx
    simp only [ratioLimit,scale,ite_true,div_pow,inv_pow]
    field_simp [pow_ne_zero _ hz, pow_ne_zero _ hx]

theorem scale_fixed_zero (typ : Bool) {α : Type u} {l : Filter α} {m : α → ℕ} {z : ℂ}
    (hg : Good typ z) (hm : Tendsto m l atTop) :
    Tendsto (fun x => scale typ (m x) z) l (𝓝 0) := by
  cases typ
  · have h : ‖1+z‖ < 1 := by simpa [Good] using hg
    simpa [scale,Function.comp_def] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).comp hm
  · have h : 1 < ‖1+z‖ := by simpa [Good] using hg
    have hi : ‖(1+z)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    simpa [scale,Function.comp_def] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hi).comp hm

theorem scale_scaled_zero (typ : Bool) {α : Type u} {l : Filter α}
    {m : α → ℕ} {w : α → ℂ} {z w₀ : ℂ}
    (hz : 1+z ≠ 0) (hg : Good typ z) (hm : Tendsto m l atTop) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun x => scale typ (m x) (scaled z (m x) (w x))) l (𝓝 0) := by
  have h := (scale_ratio_limit typ hz hm hw).mul (scale_fixed_zero typ hg hm)
  apply (show Tendsto (fun x => (scale typ (m x) (scaled z (m x) (w x))/scale typ (m x) z)*scale typ (m x) z) l (𝓝 0) by simpa using h).congr
  intro x
  exact div_mul_cancel₀ _ (scale_ne_zero typ _ hz)

theorem denom_limit (typ : Bool) {α : Type u} {l : Filter α}
    {m : α → ℕ} {w : α → ℂ} {z w₀ : ℂ}
    (hz : 1+z ≠ 0) (hg : Good typ z) (hm : Tendsto m l atTop) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun x => denom typ (m x) (scaled z (m x) (w x))) l (𝓝 (limitDenom typ z)) := by
  have hs := scaled_limit (z := z) hm hw
  have hp := scale_scaled_zero typ hz hg hm hw
  cases typ
  · simpa only [denom,limitDenom,Bool.false_eq_true,ite_false,mul_zero,zero_add] using
      (((hs.const_add 1).pow 2).mul hp).add (hs.mul ((hs.const_mul 2).const_add 1))
  · simpa only [denom,limitDenom,ite_true,mul_zero,add_zero,mul_one] using
      (hs.const_add 1).mul ((hs.mul hp).const_add 1)

theorem limitDenom_ne (typ : Bool) {z : ℂ} (hz : 1+z ≠ 0) (hz0 : z ≠ 0)
    (hz2 : 1+2*z ≠ 0) : limitDenom typ z ≠ 0 := by
  cases typ
  · exact mul_ne_zero hz0 hz2
  · exact hz

theorem limitCoeff_ne (typ : Bool) {z : ℂ} (hz : 1+z ≠ 0) (hz0 : z ≠ 0)
    (hz2 : 1+2*z ≠ 0) : limitCoeff typ z ≠ 0 :=
  div_ne_zero (pow_ne_zero _ hz0) (limitDenom_ne typ hz hz0 hz2)

theorem coeff_limit (typ : Bool) {α : Type u} {l : Filter α}
    {m : α → ℕ} {w : α → ℂ} {z w₀ : ℂ}
    (hz : 1+z ≠ 0) (hz0 : z ≠ 0) (hz2 : 1+2*z ≠ 0) (hg : Good typ z)
    (hm : Tendsto m l atTop) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun x => coeff typ (m x) (scaled z (m x) (w x))) l (𝓝 (limitCoeff typ z)) :=
  ((scaled_limit (z := z) hm hw).pow 2).div (denom_limit typ hz hg hm hw)
    (limitDenom_ne typ hz hz0 hz2)

theorem branchA_eventually_ne (typ : Bool) {α : Type u} {l : Filter α}
    {m : α → ℕ} {w : α → ℂ} {z w₀ : ℂ}
    (hz : 1+z ≠ 0) (hz0 : z ≠ 0) (hz2 : 1+2*z ≠ 0) (hg : Good typ z)
    (hm : Tendsto m l atTop) (hw : Tendsto w l (𝓝 w₀)) :
    ∀ᶠ x in l, branchA typ (m x) (scaled z (m x) (w x)) ≠ 0 := by
  filter_upwards [((scaled_limit (z:=z) hm hw).const_add 1).eventually_ne hz,
      (denom_limit typ hz hg hm hw).eventually_ne (limitDenom_ne typ hz hz0 hz2)] with x hs hd
  exact denom_ne_implies_branchA_ne typ _ _ hs hd

theorem hazard_factor_eventual (typ : Bool) {α : Type u} {l : Filter α}
    {m : α → ℕ} {w : α → ℂ} {z w₀ : ℂ}
    (hz : 1+z ≠ 0) (hz0 : z ≠ 0) (hz2 : 1+2*z ≠ 0) (hg : Good typ z)
    (hm : Tendsto m l atTop) (hw : Tendsto w l (𝓝 w₀)) :
    ∀ᶠ x in l, hazard typ (m x) (scaled z (m x) (w x)) =
      coeff typ (m x) (scaled z (m x) (w x))*scale typ (m x) (scaled z (m x) (w x)) := by
  filter_upwards [((scaled_limit (z:=z) hm hw).const_add 1).eventually_ne hz,
      (denom_limit typ hz hg hm hw).eventually_ne (limitDenom_ne typ hz hz0 hz2)] with x hs hd
  exact hazard_factor typ _ _ hs hd

theorem hazard_scaled_zero (typ : Bool) {α : Type u} {l : Filter α}
    {m : α → ℕ} {w : α → ℂ} {z w₀ : ℂ}
    (hz : 1+z ≠ 0) (hz0 : z ≠ 0) (hz2 : 1+2*z ≠ 0) (hg : Good typ z)
    (hm : Tendsto m l atTop) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun x => hazard typ (m x) (scaled z (m x) (w x))) l (𝓝 0) := by
  have h := (coeff_limit typ hz hz0 hz2 hg hm hw).mul (scale_scaled_zero typ hz hg hm hw)
  exact (by simpa using h : Tendsto (fun x => coeff typ (m x) (scaled z (m x) (w x))*scale typ (m x) (scaled z (m x) (w x))) l (𝓝 0)).congr'
    (by filter_upwards [hazard_factor_eventual typ hz hz0 hz2 hg hm hw] with x hx; exact hx.symm)

theorem hazard_fixed_zero (typ : Bool) {z : ℂ} (hz : 1+z ≠ 0) (hz0 : z ≠ 0)
    (hz2 : 1+2*z ≠ 0) (hg : Good typ z) :
    Tendsto (fun m => hazard typ m z) atTop (𝓝 0) := by
  simpa only [scaled,zero_div,add_zero,id_eq] using
    hazard_scaled_zero typ (α:=ℕ) hz hz0 hz2 hg tendsto_id
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0))

theorem hazard_ratio_limit (typ : Bool) {α : Type u} {l : Filter α}
    {m : α → ℕ} {w : α → ℂ} {z w₀ : ℂ}
    (hz : 1+z ≠ 0) (hz0 : z ≠ 0) (hz2 : 1+2*z ≠ 0) (hg : Good typ z)
    (hm : Tendsto m l atTop) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun x => hazard typ (m x) (scaled z (m x) (w x))/hazard typ (m x) z) l
      (𝓝 (ratioLimit typ z w₀)) := by
  have hc0 : Tendsto (fun x => coeff typ (m x) z) l (𝓝 (limitCoeff typ z)) := by
    simpa only [scaled,zero_div,add_zero,id_eq] using
      coeff_limit typ hz hz0 hz2 hg hm (tendsto_const_nhds : Tendsto (fun _ : α => (0:ℂ)) l (𝓝 0))
  have hratio := ((coeff_limit typ hz hz0 hz2 hg hm hw).div hc0 (limitCoeff_ne typ hz hz0 hz2)).mul
    (scale_ratio_limit typ hz hm hw)
  rw [div_self (limitCoeff_ne typ hz hz0 hz2),one_mul] at hratio
  have hfact0 : ∀ᶠ x in l, hazard typ (m x) z = coeff typ (m x) z*scale typ (m x) z := by
    simpa only [scaled,zero_div,add_zero,id_eq] using
      hazard_factor_eventual typ hz hz0 hz2 hg hm (tendsto_const_nhds : Tendsto (fun _ : α => (0:ℂ)) l (𝓝 0))
  apply hratio.congr'
  filter_upwards [hazard_factor_eventual typ hz hz0 hz2 hg hm hw,hfact0] with x hx h0
  rw [hx,h0,mul_div_mul_comm]
  rfl

theorem hazard_fixed_eventually_ne (typ : Bool) {z : ℂ} (hz : 1+z ≠ 0)
    (hz0 : z ≠ 0) (hz2 : 1+2*z ≠ 0) (hg : Good typ z) :
    ∀ᶠ m : ℕ in atTop, hazard typ m z ≠ 0 := by
  have hc : Tendsto (fun m => coeff typ m z) atTop (𝓝 (limitCoeff typ z)) := by
    simpa only [scaled,zero_div,add_zero,id_eq] using
      coeff_limit typ (α:=ℕ) hz hz0 hz2 hg tendsto_id
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0))
  have hf : ∀ᶠ m : ℕ in atTop, hazard typ m z = coeff typ m z*scale typ m z := by
    simpa only [scaled,zero_div,add_zero,id_eq] using
      hazard_factor_eventual typ (α:=ℕ) hz hz0 hz2 hg tendsto_id
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0))
  filter_upwards [hc.eventually_ne (limitCoeff_ne typ hz hz0 hz2),hf] with m hm hf
  rw [hf]
  exact mul_ne_zero hm (scale_ne_zero typ m hz)


noncomputable def mult (typ : Bool) (z : ℂ) (m : ℕ) : ℕ :=
  ⌊‖hazard typ m z‖⁻¹⌋₊

noncomputable def phase (typ : Bool) (z : ℂ) (m : ℕ) : ℂ :=
  hazard typ m z / (‖hazard typ m z‖ : ℂ)

theorem hazard_inv_norm_atTop (typ : Bool) {z : ℂ} (hz : 1+z ≠ 0)
    (hz0 : z ≠ 0) (hz2 : 1+2*z ≠ 0) (hg : Good typ z) :
    Tendsto (fun m => ‖hazard typ m z‖⁻¹) atTop atTop := by
  apply tendsto_inv_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using (hazard_fixed_zero typ hz hz0 hz2 hg).norm,?_⟩
  filter_upwards [hazard_fixed_eventually_ne typ hz hz0 hz2 hg] with m hm
  exact norm_pos_iff.mpr hm

theorem mult_atTop (typ : Bool) {z : ℂ} (hz : 1+z ≠ 0)
    (hz0 : z ≠ 0) (hz2 : 1+2*z ≠ 0) (hg : Good typ z) :
    Tendsto (mult typ z) atTop atTop :=
  tendsto_nat_floor_atTop.comp (hazard_inv_norm_atTop typ hz hz0 hz2 hg)

theorem mult_norm_limit (typ : Bool) {z : ℂ} (hz : 1+z ≠ 0)
    (hz0 : z ≠ 0) (hz2 : 1+2*z ≠ 0) (hg : Good typ z) :
    Tendsto (fun m => (mult typ z m : ℝ)*‖hazard typ m z‖) atTop (𝓝 1) := by
  have h := (tendsto_nat_floor_div_atTop (R := ℝ)).comp (hazard_inv_norm_atTop typ hz hz0 hz2 hg)
  simpa only [Function.comp_def,div_inv_eq_mul,mult] using h

theorem phase_norm (typ : Bool) (z : ℂ) (m : ℕ) (hn : hazard typ m z ≠ 0) :
    ‖phase typ z m‖ = 1 := by
  unfold phase
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hn)]

theorem phase_subseq (typ : Bool) {z : ℂ} (hz : 1+z ≠ 0)
    (hz0 : z ≠ 0) (hz2 : 1+2*z ≠ 0) (hg : Good typ z) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => phase typ z (φ n)) atTop (𝓝 c) := by
  have hmem : ∀ᶠ m : ℕ in atTop, phase typ z m ∈ sphere 0 1 := by
    filter_upwards [hazard_fixed_eventually_ne typ hz hz0 hz2 hg] with m hm
    exact mem_sphere_zero_iff_norm.mpr (phase_norm typ z m hm)
  obtain ⟨c,hc,φ,hφ,ht⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq' hmem.frequently
  exact ⟨c,mem_sphere_zero_iff_norm.mp hc,φ,hφ,ht⟩

theorem weighted_hazard_limit (typ : Bool) {α : Type u} {l : Filter α}
    {m : α → ℕ} {w : α → ℂ} {z w₀ c : ℂ}
    (hz : 1+z ≠ 0) (hz0 : z ≠ 0) (hz2 : 1+2*z ≠ 0) (hg : Good typ z)
    (hm : Tendsto m l atTop) (hw : Tendsto w l (𝓝 w₀))
    (hc : Tendsto (fun x => phase typ z (m x)) l (𝓝 c)) :
    Tendsto (fun x => (mult typ z (m x) : ℂ) * hazard typ (m x) (scaled z (m x) (w x)))
       l (𝓝 (c*ratioLimit typ z w₀)) := by
  have h1 := ((mult_norm_limit typ hz hz0 hz2 hg).comp hm).ofReal
  have h1' : Tendsto (fun x => (mult typ z (m x) : ℂ)*(‖hazard typ (m x) z‖:ℂ)) l (𝓝 1) := by
    simpa only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_one] using h1
  have h := (h1'.mul hc).mul (hazard_ratio_limit typ hz hz0 hz2 hg hm hw)
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [hm.eventually (hazard_fixed_eventually_ne typ hz hz0 hz2 hg)] with x hx
  unfold phase
  field_simp [hx,Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)] <;> ring

noncomputable def limitF (typ : Bool) (z c w : ℂ) : ℂ :=
  1+beta z*Complex.exp (-(c*ratioLimit typ z w))

theorem factor_joint_limit (typ : Bool) {α : Type u} {l : Filter α}
    {m : α → ℕ} {w : α → ℂ} {z w₀ c : ℂ}
    (hz : 1+z ≠ 0) (hz0 : z ≠ 0) (hz2 : 1+2*z ≠ 0) (hg : Good typ z)
    (hm : Tendsto m l atTop) (hw : Tendsto w l (𝓝 w₀))
    (hc : Tendsto (fun x => phase typ z (m x)) l (𝓝 c)) :
    Tendsto (fun x => rootFactor typ (m x) (mult typ z (m x)) (scaled z (m x) (w x)))
      l (𝓝 (limitF typ z c w₀)) := by
  have hp : Tendsto (fun x => (mult typ z (m x) : ℂ)*(-hazard typ (m x) (scaled z (m x) (w x))))
      l (𝓝 (-(c*ratioLimit typ z w₀))) := by
    simpa only [mul_neg] using (weighted_hazard_limit typ hz hz0 hz2 hg hm hw hc).neg
  have hpow := pow_exp_limit ((mult_atTop typ hz hz0 hz2 hg).comp hm) hp
  have hscale := scaled_limit (z:=z) hm hw
  have hb := hscale.div (hscale.const_add 1) hz
  simpa only [rootFactor,limitF,beta, Function.comp_def,Pi.div_apply,sub_eq_add_neg] using
    (hb.mul hpow).const_add 1


noncomputable def kappa (typ : Bool) (z : ℂ) : ℂ :=
  if typ then -(1+z)⁻¹ else (1+z)⁻¹

theorem ratioLimit_exp (typ : Bool) (z w : ℂ) :
    ratioLimit typ z w = Complex.exp (kappa typ z * w) := by
  cases typ
  · simp [ratioLimit,kappa,div_eq_mul_inv,mul_comm]
  · simp [ratioLimit,kappa,Complex.exp_neg,div_eq_mul_inv,mul_comm]

theorem kappa_ne (typ : Bool) {z : ℂ} (hz : 1+z ≠ 0) :
    kappa typ z ≠ 0 := by cases typ <;> simp [kappa,hz]

theorem beta_ne {z : ℂ} (hz : 1+z ≠ 0) (hz0 : z ≠ 0) : beta z ≠ 0 :=
  div_ne_zero hz0 hz

theorem exists_nonzero_exp_neg {a : ℂ} (ha : a ≠ 0) :
    ∃ b : ℂ, b ≠ 0 ∧ Complex.exp (-b) = a := by
  by_cases h : Complex.log a = 0
  · have ha1 : a = 1 := by rw [← Complex.exp_log ha,h,Complex.exp_zero]
    refine ⟨-(2*(Real.pi:ℂ)*Complex.I), ?_,?_⟩
    · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    · rw [neg_neg,Complex.exp_two_pi_mul_I,ha1]
  · exact ⟨-Complex.log a,neg_ne_zero.mpr h,by rw [neg_neg,Complex.exp_log ha]⟩

theorem limitF_hasDeriv (typ : Bool) (z c w : ℂ) :
    HasDerivAt (limitF typ z c)
      (beta z * (Complex.exp (-(c*ratioLimit typ z w)) *
        (-(c*(ratioLimit typ z w*kappa typ z))))) w := by
  have h := (HasDerivAt.const_mul (kappa typ z) (hasDerivAt_id w)).cexp
  have h2 := ((h.const_mul c).neg.cexp.const_mul (beta z)).const_add 1
  convert h2 using 1
  · ext w'
    simp [limitF,ratioLimit_exp]
  · simp [ratioLimit_exp]

theorem limitF_deriv_ne (typ : Bool) {z c w : ℂ} (hz : 1+z ≠ 0)
    (hz0 : z ≠ 0) (hc : c ≠ 0) :
    beta z * (Complex.exp (-(c*ratioLimit typ z w)) *
        (-(c*(ratioLimit typ z w*kappa typ z)))) ≠ 0 := by
  apply mul_ne_zero (beta_ne hz hz0)
  apply mul_ne_zero (Complex.exp_ne_zero _)
  apply neg_ne_zero.mpr
  apply mul_ne_zero hc
  apply mul_ne_zero _ (kappa_ne typ hz)
  rw [ratioLimit_exp]
  exact Complex.exp_ne_zero _

theorem limitF_exists_simple_zero (typ : Bool) {z c : ℂ} (hz : 1+z ≠ 0)
    (hz0 : z ≠ 0) (hc : c ≠ 0) :
    ∃ w : ℂ, limitF typ z c w = 0 ∧
      ∀ᶠ w' in 𝓝[≠] w, limitF typ z c w' ≠ 0 := by
  have hb := beta_ne hz hz0
  obtain ⟨b,hb0,he⟩ := exists_nonzero_exp_neg (neg_ne_zero.mpr (inv_ne_zero hb))
  let w := Complex.log (b/c) / kappa typ z
  have hkw : kappa typ z * w = Complex.log (b/c) := by
    dsimp [w]
    exact mul_div_cancel₀ _ (kappa_ne typ hz)
  have hr : c * ratioLimit typ z w = b := by
    rw [ratioLimit_exp,hkw,Complex.exp_log (div_ne_zero hb0 hc),mul_div_cancel₀ _ hc]
  refine ⟨w,?_,(limitF_hasDeriv typ z c w).eventually_ne (limitF_deriv_ne typ hz hz0 hc)⟩
  rw [limitF,hr,he,mul_neg,mul_inv_cancel₀ hb,add_neg_cancel]

theorem compact_eventually {P : ℕ → ℂ → Prop} {K : Set ℂ}
    (hK : IsCompact K) (h : ∀ w ∈ K, ∀ᶠ q : ℕ × ℂ in atTop ×ˢ 𝓝 w, P q.1 q.2) :
    ∀ᶠ n : ℕ in atTop, ∀ w ∈ K, P n w := by
  have hprod : ∀ᶠ q : ℕ × ℂ in atTop ×ˢ 𝓝ˢ K, P q.1 q.2 :=
    hK.mem_prod_nhdsSet_of_forall h
  obtain ⟨pa,hpa,pb,hpb,hh⟩ := eventually_prod_iff.mp hprod
  filter_upwards [hpa] with n hn
  intro w hw
  exact hh hn (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hpb w hw))

theorem isolated_zero_disk {G : ℂ → ℂ} {w : ℂ}
    (h : ∀ᶠ w' in 𝓝[≠] w, G w' ≠ 0) :
    ∃ r > 0, ∀ w' ∈ sphere w r, G w' ≠ 0 := by
  obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨δ/2,by positivity,?_⟩
  intro w' hw'
  apply hsub
  refine ⟨hball ?_,?_⟩
  · rw [Metric.mem_ball,Metric.mem_sphere.mp hw']
    linarith
  · simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
    intro he
    subst w'
    rw [Metric.mem_sphere,dist_self] at hw'
    linarith

theorem sphere_nonempty_complex (w : ℂ) {r : ℝ} (hr : 0 < r) :
    (sphere w r).Nonempty := by
  refine ⟨w+(r:ℂ),?_⟩
  rw [Metric.mem_sphere,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]

theorem boundary_positive_min {G : ℂ → ℂ} {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hG : Continuous G) (hne : ∀ w' ∈ sphere w r, G w' ≠ 0) :
    ∃ d > 0, ∀ w' ∈ sphere w r, d ≤ ‖G w'‖ := by
  obtain ⟨v,hv,hm⟩ := (isCompact_sphere w r).exists_isMinOn (sphere_nonempty_complex w hr) hG.norm.continuousOn
  exact ⟨‖G v‖,norm_pos_iff.mpr (hne v hv),fun v hv' => hm hv'⟩

/-- A simple maximum-modulus form of zero stability: a holomorphic
    function small at the centre and bounded away from zero on the
    boundary must have a zero in the closed disk. -/
theorem exists_zero_disk {F : ℂ → ℂ} {w : ℂ} {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hF : DifferentiableOn ℂ F (closedBall w r))
    (hboundary : ∀ v ∈ sphere w r, d ≤ ‖F v‖) (hcenter : ‖F w‖ < d) :
    ∃ v ∈ closedBall w r, F v = 0 := by
  by_contra! hnone
  have hinv : DiffContOnCl ℂ (fun z => (F z)⁻¹) (ball w r) := by
    have hf : DifferentiableOn ℂ F (closure (ball w r)) := by
      rw [closure_ball w (ne_of_gt hr)]; exact hF
    apply hf.diffContOnCl.inv
    rw [closure_ball w (ne_of_gt hr)]
    exact hnone
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv
    (C:=d⁻¹) (z:=w) (by
      rw [frontier_ball w (ne_of_gt hr)]
      intro v hv
      rw [norm_inv]
      exact (inv_le_inv₀ (norm_pos_iff.mpr (hnone v (sphere_subset_closedBall hv))) hd).mpr
        (hboundary v hv))
    (subset_closure (mem_ball_self hr))
  rw [norm_inv] at hmax
  exact (not_le_of_gt ((inv_lt_inv₀ hd (norm_pos_iff.mpr (hnone w (mem_closedBall_self hr.le)))).mpr hcenter)) hmax

theorem rootFactor_scaled_differentiableOn (typ : Bool) (z : ℂ) (m M : ℕ) {S : Set ℂ}
    (hA : ∀ w ∈ S, branchA typ m (scaled z m w) ≠ 0)
    (hs : ∀ w ∈ S, 1+scaled z m w ≠ 0) :
    DifferentiableOn ℂ (fun w => rootFactor typ m M (scaled z m w)) S := by
  intro w hw
  have hd : DifferentiableAt ℂ (fun w => scaled z m w) w := by unfold scaled; fun_prop
  have hA' : DifferentiableAt ℂ (fun w => branchA typ m (scaled z m w)) w := by
    cases typ <;> simp only [branchA,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have hb : DifferentiableAt ℂ (fun w => beta (scaled z m w)) w :=
    hd.div (hd.const_add _) (hs w hw)
  have hh : DifferentiableAt ℂ (fun w => hazard typ m (scaled z m w)) w := by
    cases typ
    · simp only [hazard,Bool.false_eq_true,ite_false]
      exact ((hd.pow 2).mul ((hd.const_add 1).pow m)).div hA' (hA w hw)
    · simp only [hazard,ite_true]
      exact (hd.pow 2).div hA' (hA w hw)
  exact ((hb.mul ((hh.const_sub 1).pow M)).const_add 1).differentiableWithinAt


theorem complex_root_family_approx_generic (typ : Bool) {z : ℂ}
    (hz : 1+z ≠ 0) (hz0 : z ≠ 0) (hz2 : 1+2*z ≠ 0) (hg : Good typ z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m M : ℕ, 0 < m ∧ ∃ v : ℂ, dist v z < ε ∧ rootPoly typ m 1 M v = 0 := by
  obtain ⟨c,hc,φ,hφ,hphase⟩ := phase_subseq typ hz hz0 hz2 hg
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
  obtain ⟨w₀,hzero,hiso⟩ := limitF_exists_simple_zero typ hz hz0 hc0
  obtain ⟨r,hr,hrne⟩ := isolated_zero_disk hiso
  let F (n : ℕ) (w : ℂ) := rootFactor typ (φ n) (mult typ z (φ n)) (scaled z (φ n) w)
  let G := limitF typ z c
  have hG : Continuous G := continuous_iff_continuousAt.mpr (fun w => (limitF_hasDeriv typ z c w).continuousAt)
  obtain ⟨d,hd,hboundary⟩ := boundary_positive_min hr hG hrne
  have hjoint (w : ℂ) :
      Tendsto (fun q : ℕ × ℂ => F q.1 q.2) (atTop ×ˢ 𝓝 w) (𝓝 (G w)) := by
    exact factor_joint_limit typ hz hz0 hz2 hg (hφ.tendsto_atTop.comp tendsto_fst)
      tendsto_snd (hphase.comp tendsto_fst)
  have heBoundary : ∀ᶠ n : ℕ in atTop, ∀ w ∈ sphere w₀ r, d/2 ≤ ‖F n w‖ := by
    apply compact_eventually (isCompact_sphere _ _)
    intro w hw
    have hlt : d/2 < ‖G w‖ := by have := hboundary w hw; linarith
    exact (hjoint w).norm.eventually_const_le hlt
  have heCenter : ∀ᶠ n : ℕ in atTop, ‖F n w₀‖ < d/2 := by
    have ht := factor_joint_limit typ hz hz0 hz2 hg hφ.tendsto_atTop
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => w₀) atTop (𝓝 w₀)) hphase
    rw [hzero] at ht
    have h := ht.norm.eventually_lt_const (show ‖(0:ℂ)‖ < d/2 by simp; positivity)
    exact h
  have heA : ∀ᶠ n : ℕ in atTop, ∀ w ∈ closedBall w₀ r, branchA typ (φ n) (scaled z (φ n) w) ≠ 0 := by
    apply compact_eventually (isCompact_closedBall _ _)
    intro w _
    exact branchA_eventually_ne typ hz hz0 hz2 hg (hφ.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have heS : ∀ᶠ n : ℕ in atTop, ∀ w ∈ closedBall w₀ r, 1+scaled z (φ n) w ≠ 0 := by
    apply compact_eventually (isCompact_closedBall _ _)
    intro w _
    exact ((scaled_limit (z:=z) (hφ.tendsto_atTop.comp tendsto_fst) tendsto_snd).const_add 1).eventually_ne hz
  have heNear : ∀ᶠ n : ℕ in atTop, ∀ w ∈ closedBall w₀ r,
      dist (scaled z (φ n) w) z < ε := by
    apply compact_eventually (isCompact_closedBall _ _)
    intro w _
    exact (scaled_limit (z:=z) (hφ.tendsto_atTop.comp tendsto_fst) tendsto_snd).eventually
      (Metric.ball_mem_nhds z hε)
  have heM : ∀ᶠ n : ℕ in atTop, 0 < φ n := hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)
  obtain ⟨n,hm,hB,hC,hA,hS,hN⟩ :=
    (heM.and (heBoundary.and (heCenter.and (heA.and (heS.and heNear))))).exists
  have hFD : DifferentiableOn ℂ (F n) (closedBall w₀ r) :=
    rootFactor_scaled_differentiableOn typ z (φ n) (mult typ z (φ n)) hA hS
  obtain ⟨v,hv,hvzero⟩ := exists_zero_disk hr (by positivity : 0 < d/2) hFD hB hC
  refine ⟨φ n,mult typ z (φ n),hm,scaled z (φ n) v,hN v hv,?_⟩
  rw [rootPoly_factor typ _ _ _ (hA v hv) (hS v hv)]
  change _ * F n v = 0
  rw [hvzero,mul_zero]

def GenericTarget : Set ℂ :=
  {z | 1+z ≠ 0 ∧ z ≠ 0 ∧ 1+2*z ≠ 0 ∧ ‖1+z‖ ≠ 1}

theorem genericTarget_dense : Dense GenericTarget := by
  let S : Set ℂ := (sphere (-1:ℂ) 1)ᶜ
  have hS : Dense S := interior_eq_empty_iff_dense_compl.mp (interior_sphere (-1:ℂ) one_ne_zero)
  have hOpenS : IsOpen S := isClosed_sphere.isOpen_compl
  have h1 := hS.inter_of_isOpen_right (dense_compl_singleton (-1:ℂ)) isOpen_compl_singleton
  have h2 := h1.inter_of_isOpen_right (dense_compl_singleton (0:ℂ)) isOpen_compl_singleton
  have h3 := h2.inter_of_isOpen_right (dense_compl_singleton (-(1/2:ℂ))) isOpen_compl_singleton
  apply h3.mono
  intro z hz
  obtain ⟨⟨⟨hs,h1⟩,h0⟩,h2⟩ := hz
  change 1+z ≠ 0 ∧ z ≠ 0 ∧ 1+2*z ≠ 0 ∧ ‖1+z‖ ≠ 1
  refine ⟨?_,h0,?_,?_⟩
  · intro h
    exact h1 (by change z = -1; linear_combination h)
  · intro h
    exact h2 (by change z = -(1/2:ℂ); linear_combination h/2)
  · intro h
    apply hs
    rw [Metric.mem_sphere,dist_eq_norm,sub_neg_eq_add,add_comm,h]

def ExplicitRoot (x : ℂ) : Prop :=
  ∃ typ : Bool, ∃ m M : ℕ, 0 < m ∧ rootPoly typ m 1 M x = 0

theorem generic_in_closure {z : ℂ} (hz : z ∈ GenericTarget) :
    z ∈ closure {x | ExplicitRoot x} := by
  obtain ⟨hz,hz0,hz2,hn⟩ := hz
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hgood : ∃ typ : Bool, Good typ z := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨false,by simpa [Good]⟩
    · exact ⟨true,by simpa [Good]⟩
  obtain ⟨typ,hg⟩ := hgood
  obtain ⟨m,M,hm,v,hnear,hroot⟩ := complex_root_family_approx_generic typ hz hz0 hz2 hg ε hε
  exact ⟨v,⟨typ,m,M,hm,hroot⟩,by rwa [dist_comm]⟩

theorem explicit_roots_dense : Dense {x | ExplicitRoot x} := by
  intro z
  exact closure_minimal (fun _ h => generic_in_closure h) isClosed_closure (genericTarget_dense z)

#print axioms pow_exp_limit
#print axioms hazard_ratio_limit
#print axioms factor_joint_limit
#print axioms exists_zero_disk
#print axioms complex_root_family_approx_generic
#print axioms explicit_roots_dense

end TreeRootComplex
