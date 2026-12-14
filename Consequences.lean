import Strong

namespace Adaptive
open Filter
noncomputable section
variable {Q : Type} [Fintype Q]

theorem strongPolynomial (M : Machine Q) :
    ∀ᶠ n : ℕ in atTop,
      (∀ y, accepts M y ↔ y ∈ yes (ordinary n) (n^7)) →
      ∃ y ∈ yes (ordinary n) (n^7), accepts M y ∧
        ∀ t p, Run M y t p → 2^n * n^5 * Nat.log 2 n < 67108864*t := by
  filter_upwards [polyWindow,eventually_ge_atTop (Fintype.card Q),eventually_ge_atTop 8]
    with n h hq hn
  intro correct
  have gr : 2^Nat.log 2 n ≤ roundCount n (n^7) :=
    (Nat.pow_log_le_self 2 h.1.ne').trans
      ((Nat.le_mul_of_pos_left n (by decide : 0 < 32768)).trans (manyBlocks h))
  obtain ⟨y,hy,ha,low⟩ := strongFinite M (hq.trans Nat.lt_two_pow_self.le)
    h hn (Nat.log_pos (by decide) (by omega)) (Nat.log_le_self 2 n) gr correct
  refine ⟨y,hy,ha,?_⟩
  intro t p r
  apply Nat.lt_of_mul_lt_mul_left (a := n^2)
  linarith only [low t p r]

theorem room {μ : ℝ} (hp : 0 < μ) {C : ℕ} (hc : 2/μ < (C : ℝ)) :
    ∀ᶠ n : ℕ in atTop, 2^(n/C) ≤ roundCount n (threshold μ n) := by
  have c := (div_lt_iff₀ hp).mp hc
  have hp' : 0 < μ/2 := by linarith
  filter_upwards [eventually_gt_atTop 0,dominates 64 2
      (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hp')] with n hn dom
  unfold roundCount threshold
  rw [Nat.le_div_iff_mul_le (by positivity)]
  apply Nat.le_floor
  let g := n/C
  have ge : (g:ℝ) * C ≤ n := by exact_mod_cast (Nat.div_mul_le_self n C)
  have exp : (g:ℝ) ≤ μ/2*n := by
    linarith only [mul_le_mul_of_nonneg_left c.le (Nat.cast_nonneg g),
      mul_le_mul_of_nonneg_left ge hp.le]
  have sz : (2:ℝ)^g ≤ ((2:ℝ)^(μ/2))^n := by
    rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) exp
  have decomp : (2:ℝ)^(μ*(n:ℝ)) = ((2:ℝ)^(μ/2))^n * ((2:ℝ)^(μ/2))^n := by
    rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [decomp]
  push_cast
  apply mul_le_mul sz _ (by positivity) (by positivity)
  simpa using dom

theorem strongExponential (M : Machine Q) {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∀ y, accepts M y ↔ y ∈ yes (ordinary n) (threshold μ n)) →
      ∃ y ∈ yes (ordinary n) (threshold μ n), accepts M y ∧
        ∀ t p, Run M y t p → 2^n * threshold μ n < C*n*t := by
  obtain ⟨C,hc⟩ := exists_nat_gt (2/μ)
  have cp : 0 < C := by exact_mod_cast (lt_trans (by positivity : 0 < 2/μ) hc)
  refine ⟨67108864*(2*C),by positivity,?_⟩
  filter_upwards [expWindow hp hu,eventually_ge_atTop (Fintype.card Q),
    eventually_ge_atTop 8,eventually_ge_atTop C,room hp hc] with n h hq hn nc gr
  intro correct
  have gp : 1 ≤ n/C := (Nat.le_div_iff_mul_le cp).mpr (by simpa using nc)
  have ng : n ≤ 2*C*(n/C) := by
    linarith only [Nat.lt_div_mul_add (a := n) cp,Nat.mul_le_mul_right C gp]
  obtain ⟨y,hy,ha,low⟩ := strongFinite M (hq.trans Nat.lt_two_pow_self.le)
    h hn gp (Nat.div_le_self _ _) gr correct
  refine ⟨y,hy,ha,?_⟩
  intro t p r
  apply Nat.lt_of_mul_lt_mul_left (a := n/C)
  linarith only [low t p r,Nat.mul_le_mul_right (67108864*n*t) ng]
end
end Adaptive
