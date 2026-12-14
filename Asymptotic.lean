import Main
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Adaptive
open Filter
noncomputable section

def threshold (μ : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ)^(μ*n)⌋₊

theorem dominates (c k : ℕ) {a : ℝ} (ha : 1 < a) :
    ∀ᶠ n : ℕ in atTop, (c : ℝ) * (n : ℝ)^k ≤ a^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k ha).const_mul (c : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn
  change (c : ℝ) * ((n : ℝ)^k / a^n) < 1 at hn
  rw [← mul_div_assoc, div_lt_iff₀ (pow_pos (by linarith : 0 < a) _),one_mul] at hn
  exact hn.le

theorem expWindow {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) :
    ∀ᶠ n in atTop, Window (2^n) n (threshold μ n) := by
  have h : 1 < (2:ℝ)^μ := Real.one_lt_rpow (by norm_num) hp
  have g : 1 < (2:ℝ)/(2:ℝ)^μ := by
    rw [one_lt_div (by positivity)]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hu
  filter_upwards [eventually_gt_atTop 0,dominates 2097152 3 h,dominates 64 1 g] with n hn lo hi
  refine ⟨hn,?_,?_⟩
  · apply Nat.le_floor
    rw [Real.rpow_mul_natCast (by norm_num)]
    exact_mod_cast lo
  · rw [div_pow,pow_one,le_div_iff₀ (by positivity)] at hi
    have e : (threshold μ n : ℝ) ≤ ((2 : ℝ)^μ)^n := by
      unfold threshold
      rw [Real.rpow_mul_natCast (by norm_num)]
      exact Nat.floor_le (by positivity)
    have z := (mul_le_mul_of_nonneg_left e (show 0 ≤ (↑(64 : ℕ) : ℝ)*n by positivity)).trans hi
    exact_mod_cast z

theorem polyWindow : ∀ᶠ n : ℕ in atTop, Window (2^n) n (n^7) := by
  filter_upwards [eventually_gt_atTop 2097152,dominates 64 8 (by norm_num : (1:ℝ) < 2)]
    with n hn hi
  refine ⟨by omega,?_,?_⟩
  · have h := Nat.mul_le_mul_right (n^3) (hn.le.trans (Nat.le_self_pow (by decide : 4 ≠ 0) n))
    exact h.trans (le_of_eq (by ring))
  · have e : 64*n^8 ≤ 2^n := by exact_mod_cast hi
    exact le_trans (le_of_eq (by ring : 64*n*n^7 = 64*n^8)) e

def addresses (n : ℕ) : Address (2^n) n :=
  Fintype.equivOfCardEq (by simp [Bit,ZMod.card])

variable {Q : Type} [Fintype Q]

def HardAt (M : Machine Q) (n m : ℕ) :=
  ∀ A : Address (2^n) n,
    (∀ y, accepts M y ↔ y ∈ yes A m) →
    ∃ y ∈ yes A m, accepts M y ∧
      ∀ t p, Run M y t p → 2^n * m < 4194304*n^3*t

theorem eventual (M : Machine Q) {s : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, Window (2^n) n (s n)) :
    ∀ᶠ n in atTop, HardAt M n (s n) := by
  filter_upwards [h,eventually_ge_atTop (Fintype.card Q)] with n hn hq
  exact fun A correct => mcsp M A (hq.trans Nat.lt_two_pow_self.le) hn correct

theorem exponential (M : Machine Q) {μ : ℝ} (hp : 0 < μ) (hu : μ < 1) :
    ∀ᶠ n in atTop, HardAt M n (threshold μ n) :=
  eventual M (expWindow hp hu)

theorem polynomial (M : Machine Q) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Address (2^n) n,
      (∀ y, accepts M y ↔ y ∈ yes A (n^7)) →
      ∃ y ∈ yes A (n^7), accepts M y ∧
        ∀ t p, Run M y t p → 2^n * n^4 < 4194304*t := by
  filter_upwards [eventual M (s := fun n => n^7) polyWindow] with n h
  intro A correct
  obtain ⟨y,hy,ha,low⟩ := h A correct
  refine ⟨y,hy,ha,?_⟩
  intro t p r
  apply Nat.lt_of_mul_lt_mul_left (a := n^3)
  linarith only [low t p r]

end
end Adaptive
