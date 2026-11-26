import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A counterexample to Surányi's matrix trace inequality

The matrices and the ordered product use Mathlib's matrix operations. The universal
claim is refuted over complex Hermitian positive semidefinite matrices.
-/

open scoped ComplexOrder

namespace Suranyi

noncomputable section

abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

/-- Both sums of powers use the length of the input list. List.prod preserves order. -/
def gap (xs : List (Mat ℂ)) : ℝ :=
  let m := xs.length
  ((m - 1 : ℕ) : ℝ) * ((xs.map (fun X => X ^ m)).sum.trace).re
    + (m : ℝ) * xs.prod.trace.re
    - ((xs.sum * (xs.map (fun X => X ^ (m - 1))).sum).trace).re

def realGap (xs : List (Mat ℝ)) : ℝ :=
  let m := xs.length
  ((m - 1 : ℕ) : ℝ) * (xs.map (fun X => X ^ m)).sum.trace
    + (m : ℝ) * xs.prod.trace
    - (xs.sum * (xs.map (fun X => X ^ (m - 1))).sum).trace

def embed : Mat ℝ →+* Mat ℂ := Complex.ofRealHom.mapMatrix

@[simp] theorem trace_embed (X : Mat ℝ) : (embed X).trace.re = X.trace := by
  simp [embed, Matrix.trace, Fin.sum_univ_two]

theorem gap_embed (xs : List (Mat ℝ)) : gap (xs.map embed) = realGap xs := by
  have hs (k : ℕ) : ((xs.map embed).map (fun X => X ^ k)).sum =
      embed ((xs.map (fun X => X ^ k)).sum) := by
    rw [map_list_sum]
    simp only [List.map_map, Function.comp_def, map_pow]
  simp only [gap, realGap, List.length_map, hs, ← map_list_sum, ← map_list_prod, ← map_mul,
    trace_embed]

private def mat {K : Type*} (a b c d : K) : Mat K := !![a, b; c, d]

private theorem mat_add {K : Type*} [Add K] (a b c d e f g h : K) :
    mat a b c d + mat e f g h = mat (a + e) (b + f) (c + g) (d + h) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

private theorem mat_mul {K : Type*} [NonUnitalNonAssocSemiring K] (a b c d e f g h : K) :
    mat a b c d * mat e f g h =
      mat (a*e + b*g) (a*f + b*h) (c*e + d*g) (c*f + d*h) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_two]

private theorem mat_one {K : Type*} [Zero K] [One K] :
    (1 : Mat K) = mat 1 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

private theorem mat_trace {K : Type*} [AddCommMonoid K] (a b c d : K) :
    (mat a b c d).trace = a + d := by
  simp [mat, Matrix.trace, Fin.sum_univ_two]

private theorem mat_embed (a b c d : ℝ) :
    embed (mat a b c d) = mat (a : ℂ) b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def outer (a b : ℝ) : Mat ℝ := mat (a*a) (a*b) (b*a) (b*b)

private theorem outer_psd (a b : ℝ) : (embed (outer a b)).PosSemidef := by
  rw [outer, mat_embed]
  convert Matrix.posSemidef_vecMulVec_self_star (![↑a, ↑b] : Fin 2 → ℂ) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.vecMulVec]

private theorem scaled_outer_psd (r a b : ℝ) (hr : 0 ≤ r) :
    (embed (r • outer a b)).PosSemidef := by
  have h : embed (r • outer a b) = r • embed (outer a b) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [embed, outer, mat, Complex.real_smul]
  rw [h]
  exact (outer_psd a b).smul hr

/-- The original rational matrices. -/
def originalC : Mat ℝ := mat 13 0 0 12
def originalA : Mat ℝ := mat (13*2500/2509) (13*150/2509) (13*150/2509) (13*9/2509)
def originalB : Mat ℝ := mat (3*16/629) (3*(-200)/629) (3*(-200)/629) (3*2500/629)

private theorem originalC_psd : (embed originalC).PosSemidef := by
  have h : embed originalC = Matrix.diagonal (![13, 12] : Fin 2 → ℂ) := by
    rw [originalC, mat_embed]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mat, Matrix.diagonal_apply]
  rw [h]
  exact Matrix.PosSemidef.diagonal (fun i => by fin_cases i <;> norm_num)

private theorem originalA_psd : (embed originalA).PosSemidef := by
  have h : originalA = (13/2509 : ℝ) • outer 50 3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [originalA, outer, mat, div_mul_eq_mul_div]
  rw [h]
  exact scaled_outer_psd _ _ _ (by norm_num)

private theorem originalB_psd : (embed originalB).PosSemidef := by
  have h : originalB = (3/629 : ℝ) • outer (-4) 50 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [originalB, outer, mat, div_mul_eq_mul_div]
  rw [h]
  exact scaled_outer_psd _ _ _ (by norm_num)

def original : List (Mat ℂ) :=
  [originalC, originalC, originalC, originalC, originalC, originalA, originalB].map embed

theorem original_seven :
    original.length = 7 ∧
    (∀ X ∈ original, X.PosSemidef) ∧ gap original = -(255750 / 629 : ℝ) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [original, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    intro X h
    rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals first | exact originalC_psd | exact originalA_psd | exact originalB_psd
  · rw [original, gap_embed]
    norm_num [realGap, originalC, originalA, originalB, List.sum_cons, List.prod_cons,
      pow_succ, mat_one, mat_add, mat_mul, mat_trace]

theorem conjecture_false :
    ¬ ∀ xs : List (Mat ℂ), 2 ≤ xs.length → (∀ X ∈ xs, X.PosSemidef) → 0 ≤ gap xs := by
  intro h
  have h0 := h original (by rw [original_seven.1]; decide) original_seven.2.1
  rw [original_seven.2.2] at h0
  norm_num at h0

section Family

private def sym (d e : ℝ) : Mat ℝ := mat d e e d

private theorem sym_mul (a b c d : ℝ) :
    sym a b * sym c d = sym (a*c + b*d) (a*d + b*c) := by
  unfold sym
  rw [mat_mul]
  congr 1 <;> ring

private theorem sym_trace (a b : ℝ) : (sym a b).trace = 2*a := by
  rw [sym, mat_trace]
  ring

private theorem mat_smul (r a b c d : ℝ) :
    r • mat a b c d = mat (r*a) (r*b) (r*c) (r*d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def first (x : ℝ) : Mat ℝ := (1 + x^2)⁻¹ • outer 1 x
private def last (x : ℝ) : Mat ℝ := (1 + x^2)⁻¹ • outer x 1
private def g (x : ℝ) : ℝ := 2*x / (1 + x^2)
private def h (x : ℝ) : ℝ := (2/7) * g x

private theorem denom_ne (x : ℝ) : 1 + x^2 ≠ 0 := ne_of_gt (by positivity)

private theorem proj_sum (x : ℝ) : first x + last x = sym 1 (g x) := by
  simp only [first, last, outer, mat_smul, mat_add, sym, g]
  congr 1 <;> field_simp [denom_ne x] <;> ring

private theorem first_sq (x : ℝ) : first x * first x = first x := by
  simp only [first, outer, mat_smul, mat_mul]
  congr 1 <;> field_simp [denom_ne x]

private theorem last_sq (x : ℝ) : last x * last x = last x := by
  simp only [last, outer, mat_smul, mat_mul]
  congr 1 <;> field_simp [denom_ne x] <;> ring

private theorem idempotent_pow {M : Mat ℝ} (hM : M * M = M) (k : ℕ) :
    M ^ (k+1) = M := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, hM]

private theorem proj_prod_trace (d e x : ℝ) :
    (sym d e * (first x * last x)).trace = g x * (g x*d + e) := by
  simp only [sym, first, last, outer, mat_smul, mat_mul, mat_trace, g]
  field_simp [denom_ne x]
  ring

private theorem sym_psd (u : ℝ) (hl : -1 ≤ u) (hu : u ≤ 1) :
    (embed (sym 1 u)).PosSemidef := by
  have heq : sym 1 u = ((1+u)/2) • outer 1 1 + ((1-u)/2) • outer 1 (-1) := by
    simp only [sym, outer, mat_smul, mat_add]
    congr 1 <;> ring
  rw [heq, map_add]
  exact (scaled_outer_psd _ _ _ (by linarith)).add (scaled_outer_psd _ _ _ (by linarith))

/-- For `(I+uJ)^k = Eₖ I + u Lₖ J`, this is the pair `(Eₖ, Lₖ)`. -/
private def coeffs (u : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 => let c := coeffs u k; (c.1 + u^2*c.2, c.2 + c.1)

private theorem sym_pow (u : ℝ) (n : ℕ) :
    sym 1 u ^ n = sym (coeffs u n).1 (u * (coeffs u n).2) := by
  induction n with
  | zero => simp [coeffs, sym, mat_one]
  | succ k ih =>
    rw [pow_succ, ih, sym_mul]
    simp only [coeffs]
    congr 1 <;> ring

private theorem coeffs_zero (n : ℕ) : coeffs 0 n = (1, (n : ℝ)) := by
  induction n with
  | zero => simp [coeffs]
  | succ k ih => simp [coeffs, ih, Nat.cast_succ]

private theorem continuous_coeffs (n : ℕ) :
    (Continuous fun u : ℝ => (coeffs u n).1) ∧
    (Continuous fun u : ℝ => (coeffs u n).2) := by
  induction n with
  | zero => exact ⟨continuous_const, continuous_const⟩
  | succ k ih =>
    obtain ⟨hE, hL⟩ := ih
    constructor
    · simpa only [coeffs] using hE.add ((continuous_id.pow 2).mul hL)
    · simpa only [coeffs] using hL.add hE

private def realFamily (p : ℕ) (u x : ℝ) : List (Mat ℝ) :=
  List.replicate p (sym 1 u) ++ [first x, last x]

private theorem sum_family_powers (p k : ℕ) (u x : ℝ) :
    ((realFamily p u x).map (fun X => X^(k+1))).sum =
      sym ((p : ℝ)*(coeffs u (k+1)).1 + 1)
        ((p : ℝ)*(u*(coeffs u (k+1)).2) + g x) := by
  simp only [realFamily, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
    List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, add_zero,
    idempotent_pow (first_sq x), idempotent_pow (last_sq x), proj_sum, sym_pow,
    ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [sym, mat_smul, mat_add]

private theorem sum_family (p : ℕ) (u x : ℝ) :
    (realFamily p u x).sum = sym ((p : ℝ) + 1) ((p : ℝ)*u + g x) := by
  simpa [coeffs] using sum_family_powers p 0 u x

private theorem prod_family (p : ℕ) (u x : ℝ) :
    (realFamily p u x).prod = sym 1 u ^ p * (first x * last x) := by
  simp [realFamily, List.prod_append, List.prod_replicate]

private theorem gap_family_general (p : ℕ) (u x : ℝ) :
    realGap (realFamily p u x) =
      2 * (p : ℝ) * (u-g x) * u * (coeffs u (p+1)).2 -
      2 * (p : ℝ) * u * g x - 2 * (g x)^2 +
      ((p : ℝ)+2) * g x * (g x*(coeffs u p).1 + u*(coeffs u p).2) := by
  have hlen : (realFamily p u x).length = p+2 := by simp [realFamily]
  have hsub : p+2-1 = p+1 := by omega
  unfold realGap
  dsimp only
  rw [hlen, hsub, sum_family_powers p (p+1), sum_family_powers p p, sum_family,
    prod_family, sym_pow, sym_mul, sym_trace, sym_trace, proj_prod_trace]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  change _ = _
  have hE : (coeffs u (p+2)).1 = (coeffs u (p+1)).1 + u^2*(coeffs u (p+1)).2 := rfl
  rw [hE]
  ring

private def bracket (p : ℕ) (u : ℝ) : ℝ :=
  (49/4)*((p : ℝ)+2)*(coeffs u p).1 - 49/2 - 7*(p : ℝ) -
    5*(p : ℝ)*(coeffs u (p+1)).2 + (7/2)*((p : ℝ)+2)*(coeffs u p).2

private theorem gap_family_factor (p : ℕ) (x : ℝ) :
    realGap (realFamily p (h x) x) = (h x)^2 * bracket p (h x) := by
  have hg : g x = (7/2) * h x := by unfold h; ring
  rw [gap_family_general, hg]
  unfold bracket
  ring

private theorem bracket_at_zero (p : ℕ) : bracket p 0 = (p : ℝ)*(29-6*(p : ℝ))/4 := by
  simp only [bracket, coeffs_zero, Nat.cast_add, Nat.cast_one]
  ring

private theorem continuous_bracket (p : ℕ) : Continuous (bracket p) := by
  have hE := (continuous_coeffs p).1
  have hL := (continuous_coeffs p).2
  have hLs := (continuous_coeffs (p+1)).2
  unfold bracket
  fun_prop

private theorem continuous_h : Continuous h := by
  have hc : Continuous (fun x : ℝ => 1+x^2) := by fun_prop
  have hn : Continuous (fun x : ℝ => 2*x) := by fun_prop
  exact continuous_const.mul (hn.div hc denom_ne)

private theorem choose_x (p : ℕ) (hp : 5 ≤ p) :
    ∃ x : ℝ, 0 < x ∧ bracket p (h x) < 0 := by
  have hp' : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hneg : bracket p (h 0) < 0 := by
    have hz : h 0 = 0 := by norm_num [h, g]
    rw [hz, bracket_at_zero]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by norm_num)
  have hop : IsOpen {x : ℝ | bracket p (h x) < 0} :=
    isOpen_lt ((continuous_bracket p).comp continuous_h) continuous_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hop 0 hneg
  refine ⟨δ/2, half_pos hδ, hball ?_⟩
  change dist (δ/2) 0 < δ
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

private theorem h_bounds {x : ℝ} (hx : 0 < x) : 0 < h x ∧ h x ≤ 1 := by
  have hpos : 0 < 1+x^2 := by positivity
  have hg : g x ≤ 1 := by
    unfold g
    apply (div_le_iff₀ hpos).2
    nlinarith [sq_nonneg (x-1)]
  have hgpos : 0 < g x := by
    unfold g
    exact div_pos (by positivity) hpos
  unfold h
  constructor <;> linarith

/-- Real symmetric counterexamples of every length at least seven in dimension two. -/
theorem real_counterexamples_of_ge_seven (m : ℕ) (hm : 7 ≤ m) :
    ∃ xs : List (Mat ℝ), xs.length = m ∧
      (∀ X ∈ xs, (embed X).PosSemidef) ∧ realGap xs < 0 := by
  let p := m-2
  have hp : 5 ≤ p := by dsimp [p]; omega
  have hlen : p+2 = m := by dsimp [p]; omega
  obtain ⟨x, hx, hn⟩ := choose_x p hp
  have hb := h_bounds hx
  refine ⟨realFamily p (h x) x, ?_, ?_, ?_⟩
  · simpa [realFamily] using hlen
  · intro X hX
    simp only [realFamily, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with hX | rfl | rfl
    · obtain rfl := List.eq_of_mem_replicate hX
      exact sym_psd _ (by linarith [hb.1]) hb.2
    · exact scaled_outer_psd _ _ _ (by positivity)
    · exact scaled_outer_psd _ _ _ (by positivity)
  · rw [gap_family_factor]
    exact mul_neg_of_pos_of_neg (pow_pos hb.1 2) hn

theorem counterexamples_of_ge_seven (m : ℕ) (hm : 7 ≤ m) :
    ∃ xs : List (Mat ℂ), xs.length = m ∧
      (∀ X ∈ xs, X.PosSemidef) ∧ gap xs < 0 := by
  obtain ⟨xs, hlen, hpsd, hgap⟩ := real_counterexamples_of_ge_seven m hm
  refine ⟨xs.map embed, by simpa using hlen, ?_, by simpa only [gap_embed] using hgap⟩
  intro X hX
  obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
  exact hpsd Y hY

end Family

#print axioms original_seven
#print axioms conjecture_false
#print axioms real_counterexamples_of_ge_seven
#print axioms counterexamples_of_ge_seven

end

end Suranyi
