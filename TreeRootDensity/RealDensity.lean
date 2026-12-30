import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.Polynomial.Roots

/-! Kernel-checked elementary real-root existence machinery.
The full tree-specific density argument also requires the explicit
branch recurrences and hazard limit hypotheses in the companion proof. -/
set_option autoImplicit false
open Filter Topology Set

namespace TreeDominationRootDensity

theorem down_lower {a : ℝ} (ha : a ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * a ≤ (1 - a) ^ n := by
  have h := one_add_mul_le_pow (a := -a) (show (-2 : ℝ) ≤ -a by linarith) n
  simpa only [← sub_eq_add_neg, mul_neg] using h

theorem down_upper {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    (1 - a)^n ≤ 1 / (1 + (n : ℝ)*a) := by
  have h1 : 1 + (n : ℝ)*a ≤ (1 + a)^n :=
    one_add_mul_le_pow (by linarith) n
  have hprod : (1 - a)^n * (1 + a)^n ≤ 1 := by
    rw [← mul_pow]
    have hpos : 0 ≤ (1 - a)*(1 + a) := mul_nonneg (by linarith) (by linarith)
    have hle : (1-a)*(1+a) ≤ 1 := by nlinarith [sq_nonneg a]
    simpa using (pow_le_pow_left₀ hpos hle n)
  have hd : 0 < 1 + (n : ℝ)*a := by positivity
  apply (le_div_iff₀ hd).2
  exact le_trans (mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) n)) hprod

theorem up_lower {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    1 + (n : ℝ)*b ≤ (1 + b)^n :=
  one_add_mul_le_pow (by linarith) n

theorem up_aux {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    (1 + b)^n * (1 - (n : ℝ)*b) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      (1+b)^n * (1+b) * (1 - ((n : ℝ)+1)*b)
         = (1+b)^n * ((1+b)*(1-((n : ℝ)+1)*b)) := by ring
      _ ≤ (1+b)^n * (1-(n : ℝ)*b) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hn : 0 ≤ (n : ℝ)+1 := by positivity
        nlinarith [mul_nonneg hn (sq_nonneg b)]
      _ ≤ 1 := ih

theorem up_upper {b : ℝ} (hb : 0 ≤ b) (n : ℕ) (hn : (n : ℝ)*b < 1) :
    (1 + b)^n ≤ 1/(1-(n : ℝ)*b) := by
  exact (le_div_iff₀ (by linarith)).2 (up_aux hb n)

theorem exists_down_crossing {as al Ks Kl : ℝ}
    (has : 0 < as) (hal : 0 < al) (has1 : as < 1) (hal1 : al < 1)
    (hKs : 0 < Ks ∧ Ks < 1) (hKl : 0 < Kl ∧ Kl < 1)
    (hsmall : (1/(Kl*al)+1)*as < 1-Ks) :
    ∃ M : ℕ, Ks < (1-as)^M ∧ (1-al)^M < Kl := by
  have hKl0 : 0 < Kl := hKl.1
  let c := 1/(Kl*al)
  let M : ℕ := ⌈c⌉₊
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hlo : c ≤ (M : ℝ) := Nat.le_ceil c
  have hhi : (M : ℝ) < c+1 := Nat.ceil_lt_add_one hc
  have hMs : (M : ℝ)*as < 1-Ks := by
    calc
      (M : ℝ)*as < (c+1)*as := mul_lt_mul_of_pos_right hhi has
      _ < 1-Ks := hsmall
  have hMl : 1/Kl ≤ (M : ℝ)*al := by
    have heq : c*al = 1/Kl := by
      dsimp [c]; field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_right hlo hal.le
  refine ⟨M, ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith) (down_lower has1.le M)
  · have hden : 0 < 1+(M : ℝ)*al := by positivity
    have hstr : 1/(1+(M : ℝ)*al) < Kl := by
      apply (div_lt_iff₀ hden).2
      have hmul := mul_le_mul_of_nonneg_left hMl hKl.1.le
      have hcancel : Kl * (1/Kl) = 1 := by field_simp [ne_of_gt hKl0]
      rw [hcancel] at hmul
      nlinarith
    exact lt_of_le_of_lt (down_upper hal.le hal1.le M) hstr

theorem exists_up_crossing {bs bl Ks Kl : ℝ}
    (hbs : 0 < bs) (hbl : 0 < bl)
    (hKs : 1 < Ks) (hKl : 1 < Kl)
    (hsmall : (Kl/bl+1)*bs < 1-1/Ks) :
    ∃ M : ℕ, (1+bs)^M < Ks ∧ Kl < (1+bl)^M := by
  let c := Kl/bl
  let M : ℕ := ⌈c⌉₊
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hlo : c ≤ (M : ℝ) := Nat.le_ceil c
  have hhi : (M : ℝ) < c+1 := Nat.ceil_lt_add_one hc
  have hMs : (M : ℝ)*bs < 1-1/Ks := by
    calc
      (M : ℝ)*bs < (c+1)*bs := mul_lt_mul_of_pos_right hhi hbs
      _ < 1-1/Ks := hsmall
  have hks0 : 0 < Ks := by linarith
  have hMs1 : (M : ℝ)*bs < 1 := by
    have hp : 0 < 1/Ks := by positivity
    linarith
  have hMl : Kl ≤ (M : ℝ)*bl := by
    have heq : c*bl = Kl := by dsimp [c]; field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_right hlo hbl.le
  refine ⟨M, ?_, ?_⟩
  · have hstr : 1/(1-(M : ℝ)*bs) < Ks := by
      apply (div_lt_iff₀ (by linarith)).2
      have hmul := mul_lt_mul_of_pos_left hMs hks0
      have hcancel : Ks*(1/Ks)=1 := by field_simp
      have hh : Ks*(1-1/Ks)=Ks-1 := by rw [mul_sub, hcancel, mul_one]
      rw [hh] at hmul
      nlinarith
    exact lt_of_le_of_lt (up_upper hbs.le M hMs1) hstr
  · exact lt_of_lt_of_le (by linarith) (up_lower hbl.le M)

theorem exists_down_crossing_even {as al Ks Kl : ℝ}
    (has : 0 < as) (hal : 0 < al) (has1 : as < 1) (hal1 : al < 1)
    (_hKs : 0 < Ks ∧ Ks < 1) (hKl : 0 < Kl ∧ Kl < 1)
    (hsmall : (1/(Kl*al)+2)*as < 1-Ks) :
    ∃ M : ℕ, Even M ∧ Ks < (1-as)^M ∧ (1-al)^M < Kl := by
  have hKl0 : 0 < Kl := hKl.1
  let c := 1/(Kl*al)
  let M : ℕ := 2 * ⌈c/2⌉₊
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hceil : c/2 ≤ (⌈c/2⌉₊ : ℝ) := Nat.le_ceil _
  have hlo : c ≤ (M : ℝ) := by
    dsimp [M]
    push_cast
    linarith
  have hceil' : (⌈c/2⌉₊ : ℝ) < c/2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hhi : (M : ℝ) < c+2 := by
    dsimp [M]
    push_cast
    linarith
  have hMs : (M : ℝ)*as < 1-Ks := by
    calc
      (M : ℝ)*as < (c+2)*as := mul_lt_mul_of_pos_right hhi has
      _ < 1-Ks := hsmall
  have hMl : 1/Kl ≤ (M : ℝ)*al := by
    have heq : c*al = 1/Kl := by
      dsimp [c]; field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_right hlo hal.le
  have heven : Even M := by
    use ⌈c/2⌉₊
    simp [M, two_mul]
  refine ⟨M, heven, ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith) (down_lower has1.le M)
  · have hden : 0 < 1+(M : ℝ)*al := by positivity
    have hstr : 1/(1+(M : ℝ)*al) < Kl := by
      apply (div_lt_iff₀ hden).2
      have hmul := mul_le_mul_of_nonneg_left hMl hKl.1.le
      have hcancel : Kl * (1/Kl) = 1 := by field_simp [ne_of_gt hKl0]
      rw [hcancel] at hmul
      nlinarith
    exact lt_of_le_of_lt (down_upper hal.le hal1.le M) hstr

theorem exists_up_crossing_even {bs bl Ks Kl : ℝ}
    (hbs : 0 < bs) (hbl : 0 < bl)
    (hKs : 1 < Ks) (hKl : 1 < Kl)
    (hsmall : (Kl/bl+2)*bs < 1-1/Ks) :
    ∃ M : ℕ, Even M ∧ (1+bs)^M < Ks ∧ Kl < (1+bl)^M := by
  let c := Kl/bl
  let M : ℕ := 2 * ⌈c/2⌉₊
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hceil : c/2 ≤ (⌈c/2⌉₊ : ℝ) := Nat.le_ceil _
  have hlo : c ≤ (M : ℝ) := by
    dsimp [M]
    push_cast
    linarith
  have hceil' : (⌈c/2⌉₊ : ℝ) < c/2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hhi : (M : ℝ) < c+2 := by
    dsimp [M]
    push_cast
    linarith
  have hMs : (M : ℝ)*bs < 1-1/Ks := by
    calc
      (M : ℝ)*bs < (c+2)*bs := mul_lt_mul_of_pos_right hhi hbs
      _ < 1-1/Ks := hsmall
  have hks0 : 0 < Ks := by linarith
  have hMs1 : (M : ℝ)*bs < 1 := by
    have hp : 0 < 1/Ks := by positivity
    linarith
  have hMl : Kl ≤ (M : ℝ)*bl := by
    have heq : c*bl = Kl := by dsimp [c]; field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_right hlo hbl.le
  have heven : Even M := by
    use ⌈c/2⌉₊
    simp [M, two_mul]
  refine ⟨M, heven, ?_, ?_⟩
  · have hstr : 1/(1-(M : ℝ)*bs) < Ks := by
      apply (div_lt_iff₀ (by linarith)).2
      have hmul := mul_lt_mul_of_pos_left hMs hks0
      have hcancel : Ks*(1/Ks)=1 := by field_simp
      have hh : Ks*(1-1/Ks)=Ks-1 := by rw [mul_sub, hcancel, mul_one]
      rw [hh] at hmul
      nlinarith
    exact lt_of_le_of_lt (up_upper hbs.le M hMs1) hstr
  · exact lt_of_lt_of_le (by linarith) (up_lower hbl.le M)

theorem exists_zero_Icc {l h : ℝ} (hlh : l ≤ h) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc l h))
    (hs : (f l ≤ 0 ∧ 0 ≤ f h) ∨ (f h ≤ 0 ∧ 0 ≤ f l)) :
    ∃ z ∈ Icc l h, f z = 0 := by
  rcases hs with hsign | hsign
  · exact intermediate_value_Icc hlh hf hsign
  · exact intermediate_value_Icc' hlh hf hsign


theorem eventually_down_crossing_even
    (a b : ℕ → ℝ) {Ks Kl : ℝ}
    (hKs : 0 < Ks ∧ Ks < 1) (hKl : 0 < Kl ∧ Kl < 1)
    (ha : Tendsto a atTop (𝓝 0))
    (hr : Tendsto (fun n => a n / b n) atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < a n ∧ a n < 1 ∧ 0 < b n ∧ b n < 1) :
    ∀ᶠ n in atTop, ∃ M : ℕ, Even M ∧ Ks < (1-a n)^M ∧ (1-b n)^M < Kl := by
  have hp : Tendsto (fun n => (1/Kl : ℝ)*(a n / b n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1/Kl : ℝ))).mul hr
  have hq : Tendsto (fun n => (2 : ℝ)*a n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul ha
  have hsum : Tendsto (fun n => (1/Kl : ℝ)*(a n / b n)+2*a n) atTop (𝓝 0) := by
    simpa using hp.add hq
  filter_upwards [hpos, hsum.eventually_lt_const (show 0 < 1-Ks by linarith [hKs.2])] with n h1 h2
  obtain ⟨ha0,ha1,hb0,hb1⟩ := h1
  apply exists_down_crossing_even ha0 hb0 ha1 hb1 hKs hKl
  have heq : (1/(Kl*b n)+2)*a n = (1/Kl : ℝ)*(a n/b n)+2*a n := by
    field_simp [ne_of_gt hKl.1, ne_of_gt hb0]
  rwa [heq]

theorem eventually_up_crossing_even
    (a b : ℕ → ℝ) {Ks Kl : ℝ}
    (hKs : 1 < Ks) (hKl : 1 < Kl)
    (ha : Tendsto a atTop (𝓝 0))
    (hr : Tendsto (fun n => a n / b n) atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < a n ∧ 0 < b n) :
    ∀ᶠ n in atTop, ∃ M : ℕ, Even M ∧ (1+a n)^M < Ks ∧ Kl < (1+b n)^M := by
  have hp : Tendsto (fun n => Kl*(a n/b n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Kl)).mul hr
  have hq : Tendsto (fun n => (2 : ℝ)*a n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul ha
  have hsum : Tendsto (fun n => Kl*(a n/b n)+2*a n) atTop (𝓝 0) := by
    simpa using hp.add hq
  have hδ : 0 < 1-1/Ks := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (show 0 < Ks by linarith)).2
    linarith
  filter_upwards [hpos, hsum.eventually_lt_const hδ] with n h1 h2
  obtain ⟨ha0,hb0⟩ := h1
  apply exists_up_crossing_even ha0 hb0 hKs hKl
  have heq : (Kl/b n+2)*a n = Kl*(a n/b n)+2*a n := by
    field_simp [ne_of_gt hb0]
  rwa [heq]

def branchA (typ : Bool) (m : ℕ) (z : ℝ) : ℝ :=
  if typ then (1+z)*( (1+z)^m + z) else
    (1+z)^2*(1+z)^m + z*(1+2*z)

def branchB (typ : Bool) (m : ℕ) (z : ℝ) : ℝ :=
  if typ then branchA typ m z - z^2 else branchA typ m z - z^2*(1+z)^m

noncomputable def hazard (typ : Bool) (m : ℕ) (z : ℝ) : ℝ :=
  if typ then z^2 / branchA typ m z else z^2*(1+z)^m / branchA typ m z

def rootPoly (typ : Bool) (m ell M : ℕ) (z : ℝ) : ℝ :=
  (1+z)^ell*(branchA typ m z)^M + z*(branchB typ m z)^M

theorem branchB_ratio (typ : Bool) (m : ℕ) (z : ℝ)
    (hA : branchA typ m z ≠ 0) :
    branchB typ m z / branchA typ m z = 1 - hazard typ m z := by
  cases typ <;> simp only [branchB, hazard, Bool.false_eq_true, ↓reduceIte] <;>
    field_simp <;> ring

theorem rootPoly_factor (typ : Bool) (m ell M : ℕ) (z : ℝ)
    (hA : branchA typ m z ≠ 0) :
    rootPoly typ m ell M z =
      (branchA typ m z)^M*((1+z)^ell + z*(1-hazard typ m z)^M) := by
  have hratio := branchB_ratio typ m z hA
  have hB : branchB typ m z = branchA typ m z*(1-hazard typ m z) := by
    apply (div_eq_iff hA).mp at hratio
    linear_combination hratio
  rw [rootPoly, hB, mul_pow]
  ring

theorem rootPoly_continuous (typ : Bool) (m ell M : ℕ) :
    Continuous (rootPoly typ m ell M) := by
  change Continuous (fun z : ℝ => (1+z)^ell*(branchA typ m z)^M + z*(branchB typ m z)^M)
  cases typ <;> simp [branchA, branchB] <;> fun_prop

theorem rootPoly_sign (typ : Bool) (m ell M : ℕ) (z : ℝ)
    (hz : z < 0) (hA : branchA typ m z ≠ 0)
    (heven : Even M) :
    (0 < rootPoly typ m ell M z ↔ (1-hazard typ m z)^M < -((1+z)^ell)/z) ∧
    (rootPoly typ m ell M z < 0 ↔ -((1+z)^ell)/z < (1-hazard typ m z)^M) := by
  rw [rootPoly_factor typ m ell M z hA]
  have hp : 0 < (branchA typ m z)^M := by
    obtain ⟨j,hj⟩ := heven
    rw [hj, pow_add]
    exact mul_self_pos.mpr (pow_ne_zero j hA)
  constructor
  · rw [mul_pos_iff_of_pos_left hp, lt_div_iff_of_neg hz]
    constructor <;> intro H <;> nlinarith
  · rw [mul_neg_iff, div_lt_iff_of_neg hz]
    simp only [hp, true_and, not_lt_of_ge hp.le, false_and, or_false]
    constructor <;> intro H <;> nlinarith

theorem rootPoly_exists_from_opposite (typ : Bool) (m ell M : ℕ) (l h : ℝ)
    (hlh : l ≤ h) (hl : l < 0) (hh : h < 0)
    (hAl : branchA typ m l ≠ 0) (hAh : branchA typ m h ≠ 0)
    (hev : Even M)
    (hs : ((1-hazard typ m l)^M < -((1+l)^ell)/l ∧
           -((1+h)^ell)/h < (1-hazard typ m h)^M) ∨
          (-((1+l)^ell)/l < (1-hazard typ m l)^M ∧
           (1-hazard typ m h)^M < -((1+h)^ell)/h)) :
    ∃ z ∈ Icc l h, rootPoly typ m ell M z = 0 := by
  apply exists_zero_Icc hlh (rootPoly_continuous typ m ell M).continuousOn
  have sL := rootPoly_sign typ m ell M l hl hAl hev
  have sH := rootPoly_sign typ m ell M h hh hAh hev
  rcases hs with hsign | hsign
  · exact Or.inr ⟨(sH.2.mpr hsign.2).le, (sL.1.mpr hsign.1).le⟩
  · exact Or.inl ⟨(sL.2.mpr hsign.1).le, (sH.1.mpr hsign.2).le⟩


noncomputable def geomRatio (typ : Bool) (z : ℝ) : ℝ :=
  if typ then ((1+z)^2)⁻¹ else (1+z)^2

noncomputable def geomCoeff (typ : Bool) (parity : ℕ) (z : ℝ) (n : ℕ) : ℝ :=
  if typ then z^2 / ((1+z)*((1+z)^parity + z*(geomRatio typ z)^n))
  else z^2*(1+z)^parity / ((1+z)^2*(1+z)^parity*(geomRatio typ z)^n+z*(1+2*z))

noncomputable def geomLimit (typ : Bool) (parity : ℕ) (z : ℝ) : ℝ :=
  if typ then z^2 / ((1+z)*(1+z)^parity)
  else z^2*(1+z)^parity / (z*(1+2*z))

theorem geomCoeff_tendsto (typ : Bool) (parity : ℕ) (z : ℝ)
    (hr : 0 < geomRatio typ z ∧ geomRatio typ z < 1)
    (hz1 : 1+z ≠ 0) (hz0 : z ≠ 0) (hz2 : 1+2*z ≠ 0) :
    Tendsto (geomCoeff typ parity z) atTop (𝓝 (geomLimit typ parity z)) := by
  have hpow : Tendsto (fun n : ℕ => (geomRatio typ z)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_of_pos hr.1]; exact hr.2)
  cases typ
  · have hd : Tendsto (fun n : ℕ => (1+z)^2*(1+z)^parity*(geomRatio false z)^n+z*(1+2*z))
      atTop (𝓝 (z*(1+2*z))) := by
      simpa using ((tendsto_const_nhds (x := (1+z)^2*(1+z)^parity)).mul hpow).add
        (tendsto_const_nhds (x := z*(1+2*z)))
    have hq := (tendsto_const_nhds (x := z^2*(1+z)^parity)).div hd (mul_ne_zero hz0 hz2)
    change Tendsto (fun n : ℕ => z^2*(1+z)^parity /
      ((1+z)^2*(1+z)^parity*(geomRatio false z)^n+z*(1+2*z)))
      atTop (𝓝 (z^2*(1+z)^parity/(z*(1+2*z))))
    simpa [Pi.div_def] using hq
  · have hd : Tendsto (fun n : ℕ => (1+z)*((1+z)^parity+z*(geomRatio true z)^n))
      atTop (𝓝 ((1+z)*(1+z)^parity)) := by
      simpa using (tendsto_const_nhds (x := (1+z))).mul
        ((tendsto_const_nhds (x := (1+z)^parity)).add ((tendsto_const_nhds (x := z)).mul hpow))
    have hq := (tendsto_const_nhds (x := z^2)).div hd (mul_ne_zero hz1 (pow_ne_zero _ hz1))
    change Tendsto (fun n : ℕ => z^2 /
      ((1+z)*((1+z)^parity+z*(geomRatio true z)^n)))
      atTop (𝓝 (z^2/((1+z)*(1+z)^parity)))
    simpa [Pi.div_def] using hq

theorem hazard_geometric (typ : Bool) (parity : ℕ) (z : ℝ) (n : ℕ)
    (h : 1+z ≠ 0) :
    hazard typ (2*n+parity) z = (geomRatio typ z)^n * geomCoeff typ parity z n := by
  cases typ
  · simp [hazard, branchA, geomRatio, geomCoeff, pow_add, pow_mul]
    ring
  · have hx : (1+z)^2 ≠ 0 := pow_ne_zero 2 h
    have hp : ((1+z)^2)^n ≠ 0 := pow_ne_zero n hx
    simp [hazard, branchA, geomRatio, geomCoeff, pow_add, pow_mul, inv_pow]
    -- Field identities hold even if the shared branch denominator is zero.
    by_cases hd : (1+z)*(((1+z)^2)^n*(1+z)^parity+z) = 0
    · have hd2 : (1+z)*((1+z)^parity+z*(((1+z)^2)^n)⁻¹) = 0 := by
        rcases mul_eq_zero.mp hd with hzero | hzero
        · contradiction
        · apply mul_eq_zero.mpr; right
          field_simp [hp]
          linarith
      simp [hd,hd2]
    · field_simp [hp, hd] <;> ring

theorem geom_signed_hazard_control
    (typ : Bool) (parity : ℕ) (z σ : ℝ)
    (hr : 0 < geomRatio typ z ∧ geomRatio typ z < 1)
    (hz1 : 1+z ≠ 0) (hz0 : z ≠ 0) (hz2 : 1+2*z ≠ 0)
    (hs : 0 < σ*geomLimit typ parity z) :
    Tendsto (fun n => σ * hazard typ (2*n+parity) z) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, 0 < σ*hazard typ (2*n+parity) z ∧
       branchA typ (2*n+parity) z ≠ 0) := by
  have hc := geomCoeff_tendsto typ parity z hr hz1 hz0 hz2
  have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := geomRatio typ z)
    (by rw [abs_of_pos hr.1]; exact hr.2)
  have hσ : Tendsto (fun n => σ * geomCoeff typ parity z n) atTop
      (𝓝 (σ*geomLimit typ parity z)) :=
    (tendsto_const_nhds (x := σ)).mul hc
  constructor
  · have ht := hpow.mul hσ
    conv_rhs at ht => simp
    convert ht using 1
    funext n
    rw [hazard_geometric typ parity z n hz1]
    ring
  · filter_upwards [hσ.eventually_const_lt hs] with n hn
    have hp : 0 < σ*hazard typ (2*n+parity) z := by
      rw [hazard_geometric typ parity z n hz1]
      have ht : 0 < (geomRatio typ z)^n := pow_pos hr.1 n
      nlinarith [mul_pos ht hn]
    refine ⟨hp, ?_⟩
    intro hzero
    cases typ <;> simp [hazard, hzero] at hp

theorem geom_signed_hazard_ratio
    (typ : Bool) (parity : ℕ) (x y σ : ℝ)
    (hrx : 0 < geomRatio typ x ∧ geomRatio typ x < 1)
    (hry : 0 < geomRatio typ y ∧ geomRatio typ y < 1)
    (hxy : geomRatio typ x < geomRatio typ y)
    (hx1 : 1+x ≠ 0) (hx0 : x ≠ 0) (hx2 : 1+2*x ≠ 0)
    (hy1 : 1+y ≠ 0) (hy0 : y ≠ 0) (hy2 : 1+2*y ≠ 0)
    (hyσ : 0 < σ*geomLimit typ parity y) :
    Tendsto (fun n => (σ*hazard typ (2*n+parity) x)/(σ*hazard typ (2*n+parity) y))
     atTop (𝓝 0) := by
  have hcX := geomCoeff_tendsto typ parity x hrx hx1 hx0 hx2
  have hcY := geomCoeff_tendsto typ parity y hry hy1 hy0 hy2
  have hsX : Tendsto (fun n => σ*geomCoeff typ parity x n) atTop
      (𝓝 (σ*geomLimit typ parity x)) := (tendsto_const_nhds (x := σ)).mul hcX
  have hsY : Tendsto (fun n => σ*geomCoeff typ parity y n) atTop
      (𝓝 (σ*geomLimit typ parity y)) := (tendsto_const_nhds (x := σ)).mul hcY
  have hquot := hsX.div hsY (ne_of_gt hyσ)
  have hρ0 : 0 < geomRatio typ x / geomRatio typ y := div_pos hrx.1 hry.1
  have hρ1 : geomRatio typ x / geomRatio typ y < 1 := (div_lt_one hry.1).2 hxy
  have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := geomRatio typ x / geomRatio typ y)
    (by rwa [abs_of_pos hρ0])
  have ht := hpow.mul hquot
  change Tendsto (fun n => (geomRatio typ x/geomRatio typ y)^n *
    ((σ*geomCoeff typ parity x n)/(σ*geomCoeff typ parity y n))) atTop
     (𝓝 (0*((σ*geomLimit typ parity x)/(σ*geomLimit typ parity y)))) at ht
  rw [zero_mul] at ht
  convert ht using 1
  funext n
  rw [hazard_geometric typ parity x n hx1, hazard_geometric typ parity y n hy1, div_pow]
  ring_nf


noncomputable def threshold (ell : ℕ) (z : ℝ) := -((1+z)^ell)/z

theorem rootPoly_opposite_unordered (typ : Bool) (m ell M : ℕ) (x y : ℝ)
    (hx : x < 0) (hy : y < 0)
    (hAx : branchA typ m x ≠ 0) (hAy : branchA typ m y ≠ 0)
    (hev : Even M)
    (hs : (threshold ell x < (1-hazard typ m x)^M ∧
           (1-hazard typ m y)^M < threshold ell y) ∨
          ((1-hazard typ m x)^M < threshold ell x ∧
           threshold ell y < (1-hazard typ m y)^M)) :
    ∃ z ∈ Icc (min x y) (max x y), rootPoly typ m ell M z = 0 := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy]
    apply rootPoly_exists_from_opposite typ m ell M x y hxy hx hy hAx hAy hev
    rcases hs with hsg | hsg
    · exact Or.inr hsg
    · exact Or.inl hsg
  · rw [min_eq_right hyx, max_eq_left hyx]
    apply rootPoly_exists_from_opposite typ m ell M y x hyx hy hx hAy hAx hev
    rcases hs with hsg | hsg
    · exact Or.inl ⟨hsg.2, hsg.1⟩
    · exact Or.inr ⟨hsg.2, hsg.1⟩

theorem exists_root_geometric_positive
    (typ : Bool) (parity ell : ℕ) (x y : ℝ)
    (hxn : x < 0) (hyn : y < 0)
    (hrx : 0 < geomRatio typ x ∧ geomRatio typ x < 1)
    (hry : 0 < geomRatio typ y ∧ geomRatio typ y < 1)
    (hxy : geomRatio typ x < geomRatio typ y)
    (hx1 : 1+x ≠ 0) (hx2 : 1+2*x ≠ 0)
    (hy1 : 1+y ≠ 0) (hy2 : 1+2*y ≠ 0)
    (hsx : 0 < geomLimit typ parity x)
    (hsy : 0 < geomLimit typ parity y)
    (hKx : 0 < threshold ell x ∧ threshold ell x < 1)
    (hKy : 0 < threshold ell y ∧ threshold ell y < 1) :
    ∃ m M : ℕ, 0 < m ∧ ∃ z ∈ Icc (min x y) (max x y), rootPoly typ m ell M z = 0 := by
  obtain ⟨hx0,hxev⟩ := geom_signed_hazard_control typ parity x 1 hrx hx1 (ne_of_lt hxn) hx2 (by simpa)
  obtain ⟨hy0,hyev⟩ := geom_signed_hazard_control typ parity y 1 hry hy1 (ne_of_lt hyn) hy2 (by simpa)
  have hr := geom_signed_hazard_ratio typ parity x y 1 hrx hry hxy hx1 (ne_of_lt hxn) hx2
    hy1 (ne_of_lt hyn) hy2 (by simpa)
  simp only [one_mul] at hx0 hxev hy0 hyev hr
  have hpos : ∀ᶠ n in atTop, 0 < hazard typ (2*n+parity) x ∧ hazard typ (2*n+parity) x < 1 ∧
      0 < hazard typ (2*n+parity) y ∧ hazard typ (2*n+parity) y < 1 := by
    filter_upwards [hxev,hyev,hx0.eventually_lt_const zero_lt_one,hy0.eventually_lt_const zero_lt_one]
      with n hx hy hltx hlty
    exact ⟨hx.1,hltx,hy.1,hlty⟩
  have hc := eventually_down_crossing_even (fun n => hazard typ (2*n+parity) x)
    (fun n => hazard typ (2*n+parity) y) hKx hKy hx0 hr hpos
  have he : ∀ᶠ n in atTop, ∃ M : ℕ, Even M ∧
      threshold ell x < (1-hazard typ (2*n+parity) x)^M ∧
      (1-hazard typ (2*n+parity) y)^M < threshold ell y ∧
      branchA typ (2*n+parity) x ≠ 0 ∧ branchA typ (2*n+parity) y ≠ 0 := by
    filter_upwards [hc,hxev,hyev] with n h hxx hyy
    obtain ⟨M,hM,hcx,hcy⟩ := h
    exact ⟨M,hM,hcx,hcy,hxx.2,hyy.2⟩
  have hN : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  obtain ⟨n,hn,M,hM,hcx,hcy,hAx,hAy⟩ := (hN.and he).exists
  obtain ⟨z,hz,hroot⟩ := rootPoly_opposite_unordered typ (2*n+parity) ell M x y
    hxn hyn hAx hAy hM (Or.inl ⟨hcx,hcy⟩)
  exact ⟨2*n+parity,M,by omega,z,hz,hroot⟩

theorem exists_root_geometric_negative
    (typ : Bool) (parity ell : ℕ) (x y : ℝ)
    (hxn : x < 0) (hyn : y < 0)
    (hrx : 0 < geomRatio typ x ∧ geomRatio typ x < 1)
    (hry : 0 < geomRatio typ y ∧ geomRatio typ y < 1)
    (hxy : geomRatio typ x < geomRatio typ y)
    (hx1 : 1+x ≠ 0) (hx2 : 1+2*x ≠ 0)
    (hy1 : 1+y ≠ 0) (hy2 : 1+2*y ≠ 0)
    (hsx : geomLimit typ parity x < 0)
    (hsy : geomLimit typ parity y < 0)
    (hKx : 1 < threshold ell x)
    (hKy : 1 < threshold ell y) :
    ∃ m M : ℕ, 0 < m ∧ ∃ z ∈ Icc (min x y) (max x y), rootPoly typ m ell M z = 0 := by
  obtain ⟨hx0,hxev⟩ := geom_signed_hazard_control typ parity x (-1) hrx hx1 (ne_of_lt hxn) hx2 (by linarith)
  obtain ⟨hy0,hyev⟩ := geom_signed_hazard_control typ parity y (-1) hry hy1 (ne_of_lt hyn) hy2 (by linarith)
  have hr := geom_signed_hazard_ratio typ parity x y (-1) hrx hry hxy hx1 (ne_of_lt hxn) hx2
    hy1 (ne_of_lt hyn) hy2 (by linarith)
  simp only [neg_one_mul] at hx0 hxev hy0 hyev hr
  have hpos : ∀ᶠ n in atTop, 0 < -hazard typ (2*n+parity) x ∧
      0 < -hazard typ (2*n+parity) y := by
    filter_upwards [hxev,hyev] with n hx hy
    exact ⟨hx.1,hy.1⟩
  have hc := eventually_up_crossing_even (fun n => -hazard typ (2*n+parity) x)
    (fun n => -hazard typ (2*n+parity) y) hKx hKy hx0 hr hpos
  have he : ∀ᶠ n in atTop, ∃ M : ℕ, Even M ∧
      (1-hazard typ (2*n+parity) x)^M < threshold ell x ∧
      threshold ell y < (1-hazard typ (2*n+parity) y)^M ∧
      branchA typ (2*n+parity) x ≠ 0 ∧ branchA typ (2*n+parity) y ≠ 0 := by
    filter_upwards [hc,hxev,hyev] with n h hxx hyy
    obtain ⟨M,hM,hcx,hcy⟩ := h
    exact ⟨M,hM,hcx,hcy,hxx.2,hyy.2⟩
  have hN : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  obtain ⟨n,hn,M,hM,hcx,hcy,hAx,hAy⟩ := (hN.and he).exists
  obtain ⟨z,hz,hroot⟩ := rootPoly_opposite_unordered typ (2*n+parity) ell M x y
    hxn hyn hAx hAy hM (Or.inr ⟨hcx,hcy⟩)
  exact ⟨2*n+parity,M,by omega,z,hz,hroot⟩


theorem geomRatio_U_pos_lt (z : ℝ) (hz : z < -2) :
    0 < geomRatio true z ∧ geomRatio true z < 1 := by
  have hsq : 1 < (1+z)^2 := by
    nlinarith [mul_pos_of_neg_of_neg (show z<0 by linarith) (show z+2<0 by linarith)]
  change 0 < ((1+z)^2)⁻¹ ∧ ((1+z)^2)⁻¹ < 1
  have hpos : 0 < (1+z)^2 := by linarith
  have hdiv : 1/(1+z)^2 < (1:ℝ) := (div_lt_iff₀ hpos).2 (by linarith)
  exact ⟨by positivity, by simpa only [one_div] using hdiv⟩

theorem geomRatio_U_order {x y : ℝ} (hxy : x < y) (hy : y < -2) :
    geomRatio true x < geomRatio true y := by
  have hs : (1+y)^2 < (1+x)^2 := by
    nlinarith [mul_pos (show 0<y-x by linarith) (show 0< -2-x-y by linarith)]
  change ((1+x)^2)⁻¹ < ((1+y)^2)⁻¹
  have hp : 0 < (1+y)^2 := sq_pos_of_ne_zero (by intro H; linarith)
  simpa only [one_div] using one_div_lt_one_div_of_lt hp hs

theorem geomRatio_X_pos_lt {z : ℝ} (hlo : -2 < z) (hhi : z < 0) (hne : z ≠ -1) :
    0 < geomRatio false z ∧ geomRatio false z < 1 := by
  change 0 < (1+z)^2 ∧ (1+z)^2 < 1
  exact ⟨sq_pos_of_ne_zero (by intro h; apply hne; linarith), by
    nlinarith [mul_neg_of_neg_of_pos hhi (show 0<z+2 by linarith)]⟩

theorem geomRatio_X_left_order {l h : ℝ} (hlh : l < h) (hh : h < -1) :
    geomRatio false h < geomRatio false l := by
  change (1+h)^2 < (1+l)^2
  nlinarith [mul_pos (show 0<h-l by linarith) (show 0< -2-l-h by linarith)]

theorem geomRatio_X_right_order {l h : ℝ} (hlh : l < h) (hl : -1 < l) :
    geomRatio false l < geomRatio false h := by
  change (1+l)^2 < (1+h)^2
  nlinarith [mul_pos (show 0<h-l by linarith) (show 0< 2+l+h by linarith)]

theorem geomLimit_U_pos (z : ℝ) (hz : z < -2) : 0 < geomLimit true 1 z := by
  change 0 < z^2 / ((1+z)*(1+z)^1)
  exact div_pos (sq_pos_of_ne_zero (by intro H; linarith)) (by
    rw [pow_one]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith))

theorem geomLimit_U_neg (z : ℝ) (hz : z < -2) : geomLimit true 0 z < 0 := by
  change z^2 / ((1+z)*(1+z)^0) < 0
  exact div_neg_of_pos_of_neg (sq_pos_of_ne_zero (by intro H; linarith)) (by simp; linarith)

theorem geomLimit_X_pos (z : ℝ) (hz : z < -(1/2 : ℝ)) : 0 < geomLimit false 0 z := by
  change 0 < z^2*(1+z)^0 / (z*(1+2*z))
  exact div_pos (by simp; exact sq_pos_of_ne_zero (by intro H; linarith))
    (mul_pos_of_neg_of_neg (by linarith) (by linarith))

theorem geomLimit_X_neg (z : ℝ) (hl : -(1/2 : ℝ)<z) (hh : z<0) :
    geomLimit false 0 z < 0 := by
  change z^2*(1+z)^0 / (z*(1+2*z)) < 0
  exact div_neg_of_pos_of_neg (by simp; exact sq_pos_of_ne_zero (ne_of_lt hh))
    (mul_neg_of_neg_of_pos hh (by linarith))

theorem exists_U_interval (l h : ℝ) (hlh : l < h) (hh : h < -2)
    (hs : (0 < threshold 2 l ∧ threshold 2 l < 1 ∧
            0 < threshold 2 h ∧ threshold 2 h < 1) ∨
          (1 < threshold 2 l ∧ 1 < threshold 2 h)) :
    ∃ m M : ℕ, 0 < m ∧ ∃ z ∈ Icc l h, rootPoly true m 2 M z = 0 := by
  have hl : l < -2 := lt_trans hlh hh
  have hl1 : 1+l ≠ 0 := by intro H; linarith
  have hl2 : 1+2*l ≠ 0 := by intro H; linarith
  have hh1 : 1+h ≠ 0 := by intro H; linarith
  have hh2 : 1+2*h ≠ 0 := by intro H; linarith
  rcases hs with ⟨hKl0,hKl1,hKh0,hKh1⟩ | ⟨hKl,hKh⟩
  · obtain ⟨m,M,hm,z,hz,hroot⟩ := exists_root_geometric_positive true 1 2 l h (by linarith) (by linarith)
      (geomRatio_U_pos_lt l hl) (geomRatio_U_pos_lt h hh) (geomRatio_U_order hlh hh)
      hl1 hl2 hh1 hh2 (geomLimit_U_pos l hl) (geomLimit_U_pos h hh) ⟨hKl0,hKl1⟩ ⟨hKh0,hKh1⟩
    exact ⟨m,M,hm,z,by simpa [min_eq_left hlh.le,max_eq_right hlh.le] using hz,hroot⟩
  · obtain ⟨m,M,hm,z,hz,hroot⟩ := exists_root_geometric_negative true 0 2 l h (by linarith) (by linarith)
      (geomRatio_U_pos_lt l hl) (geomRatio_U_pos_lt h hh) (geomRatio_U_order hlh hh)
      hl1 hl2 hh1 hh2 (geomLimit_U_neg l hl) (geomLimit_U_neg h hh) hKl hKh
    exact ⟨m,M,hm,z,by simpa [min_eq_left hlh.le,max_eq_right hlh.le] using hz,hroot⟩

theorem exists_X_left_interval (l h : ℝ) (hlh : l < h) (hl : -2 < l) (hh : h < -1) :
    ∃ m M : ℕ, 0 < m ∧ ∃ z ∈ Icc l h, rootPoly false m 2 M z = 0 := by
  have hlN : l < -1 := lt_trans hlh hh
  have hhL : -2 < h := lt_trans hl hlh
  have hK (z : ℝ) (hlo : -2 < z) (hhi : z < -1) : 0 < threshold 2 z ∧ threshold 2 z < 1 := by
    unfold threshold
    have hneg : z < 0 := by linarith
    constructor
    · exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (sq_pos_of_ne_zero (by intro H; linarith))) hneg
    · apply (div_lt_iff_of_neg hneg).2
      have hm := mul_neg_of_neg_of_pos (show z+1<0 by linarith) (show z+2>0 by linarith)
      nlinarith
  obtain ⟨m,M,hm,z,hz,hroot⟩ := exists_root_geometric_positive false 0 2 h l (by linarith) (by linarith)
    (geomRatio_X_pos_lt hhL (by linarith) (by intro H; linarith))
    (geomRatio_X_pos_lt hl (by linarith) (by intro H; linarith))
    (geomRatio_X_left_order hlh hh)
    (by intro H; linarith) (by intro H; linarith) (by intro H; linarith) (by intro H; linarith)
    (geomLimit_X_pos h (by linarith)) (geomLimit_X_pos l (by linarith)) (hK h hhL hh) (hK l hl hlN)
  exact ⟨m,M,hm,z,by simpa [min_eq_right hlh.le,max_eq_left hlh.le] using hz,hroot⟩

theorem exists_X_middle_interval (l h : ℝ) (hlh : l < h) (hl : -1 < l) (hh : h < -(1/2 : ℝ)) :
    ∃ m M : ℕ, 0 < m ∧ ∃ z ∈ Icc l h, rootPoly false m 1 M z = 0 := by
  have hlN : l < -(1/2:ℝ) := lt_trans hlh hh
  have hhL : -1 < h := lt_trans hl hlh
  have hK (z : ℝ) (hlo : -1 < z) (hhi : z < -(1/2:ℝ)) : 0 < threshold 1 z ∧ threshold 1 z < 1 := by
    unfold threshold; rw [pow_one]
    have hneg : z < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg (by linarith) hneg, (div_lt_iff_of_neg hneg).2 (by linarith)⟩
  obtain ⟨m,M,hm,z,hz,hroot⟩ := exists_root_geometric_positive false 0 1 l h (by linarith) (by linarith)
    (geomRatio_X_pos_lt (by linarith) (by linarith) (by intro H; linarith))
    (geomRatio_X_pos_lt (by linarith) (by linarith) (by intro H; linarith))
    (geomRatio_X_right_order hlh hl)
    (by intro H; linarith) (by intro H; linarith) (by intro H; linarith) (by intro H; linarith)
    (geomLimit_X_pos l hlN) (geomLimit_X_pos h hh) (hK l hl hlN) (hK h hhL hh)
  exact ⟨m,M,hm,z,by simpa [min_eq_left hlh.le,max_eq_right hlh.le] using hz,hroot⟩

theorem exists_X_right_interval (l h : ℝ) (hlh : l < h) (hl : -(1/2:ℝ) < l) (hh : h < 0) :
    ∃ m M : ℕ, 0 < m ∧ ∃ z ∈ Icc l h, rootPoly false m 1 M z = 0 := by
  have hlN : l < 0 := lt_trans hlh hh
  have hhL : -(1/2:ℝ) < h := lt_trans hl hlh
  have hK (z : ℝ) (hlo : -(1/2:ℝ) < z) (hhi : z < 0) : 1 < threshold 1 z := by
    unfold threshold; rw [pow_one]
    apply (lt_div_iff_of_neg hhi).2
    linarith
  obtain ⟨m,M,hm,z,hz,hroot⟩ := exists_root_geometric_negative false 0 1 l h hlN hh
    (geomRatio_X_pos_lt (by linarith) hlN (by intro H; linarith))
    (geomRatio_X_pos_lt (by linarith) hh (by intro H; linarith))
    (geomRatio_X_right_order hlh (by linarith))
    (by intro H; linarith) (by intro H; linarith) (by intro H; linarith) (by intro H; linarith)
    (geomLimit_X_neg l hl hlN) (geomLimit_X_neg h hhL hh) (hK l hl hlN) (hK h hhL hh)
  exact ⟨m,M,hm,z,by simpa [min_eq_left hlh.le,max_eq_right hlh.le] using hz,hroot⟩


/-- Approximation by real roots of the explicit two polynomial families. -/
def ApproxRoot (z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ typ : Bool, ∃ m ell M : ℕ,
    0 < m ∧ 0 < ell ∧ ∃ x : ℝ, |x-z| < ε ∧ rootPoly typ m ell M x = 0

theorem approxRoot_of_local
    (z : ℝ) (P : ℝ → Prop) (hP : ∀ᶠ x in 𝓝 z, P x)
    (hr : ∀ l h : ℝ, l < h → P l → P h →
      ∃ typ : Bool, ∃ m ell M : ℕ, 0 < m ∧ 0 < ell ∧ ∃ x ∈ Icc l h, rootPoly typ m ell M x = 0) :
    ApproxRoot z := by
  intro ε hε
  obtain ⟨δ,hδ,hlocal⟩ := Metric.eventually_nhds_iff.mp hP
  let d := min δ ε / 2
  have hd0 : 0 < d := by dsimp [d]; positivity
  have hdδ : d < δ := by dsimp [d]; have := min_le_left δ ε; linarith
  have hdε : d < ε := by dsimp [d]; have := min_le_right δ ε; linarith
  have hl : P (z-d) := hlocal (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd0]; exact hdδ)
  have hh : P (z+d) := hlocal (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd0]; exact hdδ)
  obtain ⟨typ,m,ell,M,hm,hell,x,hx,hroot⟩ := hr (z-d) (z+d) (by linarith) hl hh
  exact ⟨typ,m,ell,M,hm,hell,x,abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩,hroot⟩

theorem threshold_continuousAt (ell : ℕ) (z : ℝ) (hz : z ≠ 0) :
    ContinuousAt (threshold ell) z := by
  have hc : Continuous (fun x : ℝ => -((1+x)^ell)) := by fun_prop
  exact hc.continuousAt.div continuousAt_id hz

theorem approxRoot_U {z : ℝ} (hz : z < -2) (hne : threshold 2 z ≠ 1) :
    ApproxRoot z := by
  have hK : 0 < threshold 2 z := by
    unfold threshold
    exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (sq_pos_of_ne_zero (by intro H; linarith))) (by linarith)
  have hc := threshold_continuousAt 2 z (ne_of_lt (show z<0 by linarith))
  have hlt : ∀ᶠ x : ℝ in 𝓝 z, x < -2 :=
    continuousAt_id.eventually_lt continuousAt_const hz
  rcases lt_or_gt_of_ne hne with hlow | hhigh
  · have hp : ∀ᶠ x : ℝ in 𝓝 z, 0 < threshold 2 x :=
      continuousAt_const.eventually_lt hc hK
    have hq : ∀ᶠ x : ℝ in 𝓝 z, threshold 2 x < 1 :=
      hc.eventually_lt continuousAt_const hlow
    apply approxRoot_of_local z (fun x => x < -2 ∧ 0 < threshold 2 x ∧ threshold 2 x < 1)
    · filter_upwards [hlt,hp,hq] with x h1 h2 h3
      exact ⟨h1,h2,h3⟩
    · intro l h hlh hl hh
      obtain ⟨m,M,hm,x,hx,hroot⟩ := exists_U_interval l h hlh hh.1
        (Or.inl ⟨hl.2.1,hl.2.2,hh.2.1,hh.2.2⟩)
      exact ⟨true,m,2,M,hm,by omega,x,hx,hroot⟩
  · have hq : ∀ᶠ x : ℝ in 𝓝 z, 1 < threshold 2 x :=
      continuousAt_const.eventually_lt hc hhigh
    apply approxRoot_of_local z (fun x => x < -2 ∧ 1 < threshold 2 x)
    · exact hlt.and hq
    · intro l h hlh hl hh
      obtain ⟨m,M,hm,x,hx,hroot⟩ := exists_U_interval l h hlh hh.1 (Or.inr ⟨hl.2,hh.2⟩)
      exact ⟨true,m,2,M,hm,by omega,x,hx,hroot⟩

theorem approxRoot_X_left {z : ℝ} (hl : -2 < z) (hh : z < -1) : ApproxRoot z := by
  apply approxRoot_of_local z (fun x => -2 < x ∧ x < -1) (Ioo_mem_nhds hl hh)
  intro l h hlh hlo hhi
  obtain ⟨m,M,hm,x,hx,hroot⟩ := exists_X_left_interval l h hlh hlo.1 hhi.2
  exact ⟨false,m,2,M,hm,by omega,x,hx,hroot⟩

theorem approxRoot_X_middle {z : ℝ} (hl : -1 < z) (hh : z < -(1/2:ℝ)) : ApproxRoot z := by
  apply approxRoot_of_local z (fun x => -1 < x ∧ x < -(1/2:ℝ)) (Ioo_mem_nhds hl hh)
  intro l h hlh hlo hhi
  obtain ⟨m,M,hm,x,hx,hroot⟩ := exists_X_middle_interval l h hlh hlo.1 hhi.2
  exact ⟨false,m,1,M,hm,by omega,x,hx,hroot⟩

theorem approxRoot_X_right {z : ℝ} (hl : -(1/2:ℝ) < z) (hh : z < 0) : ApproxRoot z := by
  apply approxRoot_of_local z (fun x => -(1/2:ℝ) < x ∧ x < 0) (Ioo_mem_nhds hl hh)
  intro l h hlh hlo hhi
  obtain ⟨m,M,hm,x,hx,hroot⟩ := exists_X_right_interval l h hlh hlo.1 hhi.2
  exact ⟨false,m,1,M,hm,by omega,x,hx,hroot⟩

theorem approxRoot_nonexceptional {z : ℝ} (hz : z < 0)
    (h2 : z ≠ -2) (h1 : z ≠ -1) (hhalf : z ≠ -(1/2:ℝ))
    (hU : threshold 2 z ≠ 1) : ApproxRoot z := by
  rcases lt_or_gt_of_ne h2 with h | h
  · exact approxRoot_U h hU
  rcases lt_or_gt_of_ne h1 with h' | h'
  · exact approxRoot_X_left h h'
  rcases lt_or_gt_of_ne hhalf with h'' | h''
  · exact approxRoot_X_middle h' h''
  · exact approxRoot_X_right h'' hz


noncomputable def exceptions : Set ℝ :=
  ({(-2:ℝ),-1,-(1/2:ℝ)} : Set ℝ) ∪ {z | z^2+3*z+1=0}

theorem exceptions_finite : exceptions.Finite := by
  let q : Polynomial ℝ := Polynomial.X^2 + Polynomial.C 3 * Polynomial.X + 1
  have hq : q ≠ 0 := by
    intro H
    have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff 2) H
    norm_num [q, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one] at hcoeff
  have hsub : {z : ℝ | z^2+3*z+1=0} ⊆ {z : ℝ | q.IsRoot z} := by
    intro z hz
    simpa [Polynomial.IsRoot, q] using hz
  apply Set.Finite.union
  · exact Set.Finite.insert _ <| Set.Finite.insert _ <| Set.finite_singleton _
  · exact (Polynomial.finite_setOfPred_isRoot hq).subset hsub

/-- Every point of the nonpositive real axis is approximated by roots
    of the explicit combinatorial branch polynomial family. -/
theorem explicit_root_family_dense_real (z : ℝ) (hz : z ≤ 0) : ApproxRoot z := by
  intro ε hε
  have hinf := Set.Ioo_infinite (show z-ε/2 < z by linarith)
  obtain ⟨y,hy,hyexc⟩ := (hinf.sdiff exceptions_finite).nonempty
  have hyneg : y < 0 := lt_of_lt_of_le hy.2 hz
  have h2 : y ≠ -2 := by intro H; apply hyexc; simp [exceptions,H]
  have h1 : y ≠ -1 := by intro H; apply hyexc; simp [exceptions,H]
  have hh : y ≠ -(1/2:ℝ) := by intro H; apply hyexc; simp [exceptions,H]
  have hu : threshold 2 y ≠ 1 := by
    intro H; apply hyexc; right
    change y^2+3*y+1=0
    unfold threshold at H
    field_simp [ne_of_lt hyneg] at H
    nlinarith
  obtain ⟨typ,m,ell,M,hm,hell,x,hxy,hroot⟩ := approxRoot_nonexceptional hyneg h2 h1 hh hu (ε/2) (by positivity)
  have hyz : |y-z| < ε/2 := abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  refine ⟨typ,m,ell,M,hm,hell,x,?_,hroot⟩
  have htri := abs_add_le (x-y) (y-z)
  rw [show x-y+(y-z)=x-z by ring] at htri
  linarith


theorem rootPoly_pos_of_nonneg (typ : Bool) (m ell M : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 < rootPoly typ m ell M z := by
  have hA : 0 < branchA typ m z := by
    cases typ <;> simp [branchA] <;> positivity
  have hB : 0 < branchB typ m z := by
    cases typ
    · have heq : branchB false m z = (1+2*z)*(1+z)^m+z*(1+2*z) := by
        simp [branchB, branchA]; ring
      rw [heq]; positivity
    · have heq : branchB true m z = (1+z)*(1+z)^m+z := by
        simp [branchB, branchA]; ring
      rw [heq]; positivity
  unfold rootPoly
  exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos (by linarith) ell) (pow_pos hA M))
    (mul_nonneg hz (pow_nonneg hB.le M))

theorem rootPoly_zero_is_negative {typ : Bool} {m ell M : ℕ} {z : ℝ}
    (h : rootPoly typ m ell M z = 0) : z < 0 := by
  by_contra hn
  have hp := rootPoly_pos_of_nonneg typ m ell M (le_of_not_gt hn)
  linarith

/-- Negative roots of explicit reciprocal polynomial family approximate
    every strictly negative target. The combinatorial identification
    with domination polynomials is recorded separately. -/
theorem reciprocal_root_family_dense_real {x₀ : ℝ} (hx₀ : x₀ < 0)
    (ε : ℝ) (hε : ε > 0) :
    ∃ typ : Bool, ∃ m ell M : ℕ, 0 < m ∧ 0 < ell ∧ ∃ x : ℝ,
      x < 0 ∧ |x-x₀| < ε ∧ rootPoly typ m ell M x⁻¹ = 0 := by
  let z₀ := x₀⁻¹
  have hz₀ : z₀ < 0 := inv_lt_zero'.mpr hx₀
  have hcont : ContinuousAt (fun z : ℝ => z⁻¹) z₀ := continuousAt_id.inv₀ (ne_of_lt hz₀)
  obtain ⟨δ,hδ,hδmap⟩ := Metric.continuousAt_iff.mp hcont ε hε
  obtain ⟨typ,m,ell,M,hm,hell,z,hnear,hroot⟩ := explicit_root_family_dense_real z₀ hz₀.le δ hδ
  have hnear' : dist z z₀ < δ := by simpa [Real.dist_eq] using hnear
  have hinv := hδmap hnear'
  have hz := rootPoly_zero_is_negative hroot
  refine ⟨typ,m,ell,M,hm,hell,z⁻¹,inv_lt_zero'.mpr hz,?_,?_⟩
  · have hzEq : z₀⁻¹ = x₀ := by simp [z₀]
    simpa [Real.dist_eq, hzEq] using hinv
  · simpa using hroot

#print axioms exists_down_crossing
#print axioms exists_up_crossing
#print axioms exists_zero_Icc
#print axioms exists_down_crossing_even
#print axioms exists_up_crossing_even
#print axioms eventually_down_crossing_even
#print axioms eventually_up_crossing_even
#print axioms rootPoly_exists_from_opposite
#print axioms geomCoeff_tendsto
#print axioms hazard_geometric
#print axioms geom_signed_hazard_control
#print axioms geom_signed_hazard_ratio
#print axioms exists_root_geometric_positive
#print axioms exists_root_geometric_negative
#print axioms exists_U_interval
#print axioms exists_X_left_interval
#print axioms exists_X_middle_interval
#print axioms exists_X_right_interval
#print axioms approxRoot_nonexceptional
#print axioms explicit_root_family_dense_real
#print axioms reciprocal_root_family_dense_real
end TreeDominationRootDensity
