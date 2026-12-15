module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.Ring.Nat
import Lean.Elab.Tactic.Omega

/-! Cross-multiplied layer bounds for arbitrary extension costs. -/

public section

namespace BlockSearch

private theorem rising {n k d : ℕ} (h : k ≤ d) (hd : d ≤ n/2) :
    n.choose k ≤ n.choose d := by
  induction h using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j hj ih =>
    exact (Nat.choose_le_succ_of_lt_half_left (hj.trans_le hd)).trans ih

/-- For small target sizes, just use membership tests. -/
theorem smallLayer {n k d : ℕ} (h : k ≤ d) (hd : 4*d ≤ n) :
    n.choose k * n^d ≤ 2^n * (4*d)^d := by
  have hh : n^d ≤ 2^d * (n-d).descFactorial d := by
    calc
      _ ≤ (2*(n-d+1-d))^d := Nat.pow_le_pow_left (by omega) _
      _ = _ := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
  have mul : n.choose d * (n-d).descFactorial d =
      n.choose (2*d) * (2*d).descFactorial d := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
        mul_left_comm, mul_left_comm (n.choose (2*d)), Nat.choose_mul (show d ≤ 2*d by omega),
        show 2*d-d=d by omega]
  calc
    _ ≤ n.choose d * (2^d * (n-d).descFactorial d) :=
      Nat.mul_le_mul (rising h (by omega)) hh
    _ = 2^d * (n.choose (2*d) * (2*d).descFactorial d) := by rw [mul_left_comm, mul]
    _ ≤ 2^d * (2^n * (2*d)^d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.choose_le_two_pow _ _)
        (Nat.descFactorial_le_pow _ _))
    _ = _ := by rw [mul_left_comm, ← mul_pow, show 2 * (2*d) = 4*d by omega]

/-- For larger target sizes leave exactly d elements to the extension routine. -/
theorem largeLayer {n k d : ℕ} (h : d ≤ k) :
    n.choose (k-d) * n^d ≤ k.choose (k-d) * (2^n * (2*d)^d) := by
  have hh : n^d ≤ (n+d).choose d * d^d := by
    calc
      _ ≤ (n+d+1-d)^d := Nat.pow_le_pow_left (by omega) _
      _ ≤ (n+d).descFactorial d := Nat.pow_sub_le_descFactorial _ _
      _ = (n+d).choose d * d.factorial := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.factorial_le_pow _)
  have mul : n.choose (k-d) * (n+d).choose d = k.choose (k-d) * (n+d).choose k := by
    rw [mul_comm, Nat.choose_symm h, mul_comm (k.choose d), Nat.choose_mul h,
        Nat.add_sub_cancel]
  calc
    _ ≤ n.choose (k-d) * ((n+d).choose d * d^d) := Nat.mul_le_mul_left _ hh
    _ = k.choose (k-d) * ((n+d).choose k * d^d) := by rw [← mul_assoc, mul, mul_assoc]
    _ ≤ k.choose (k-d) * (2^(n+d) * d^d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
    _ = _ := by rw [pow_add, mul_assoc (2^n), mul_pow]

/-- Cross-multiplied comparison to each option d in equation (7). -/
theorem rate (g : ℕ → ℕ) (gz : g 0 = 1) (gp : ∀ j, 1 ≤ g j)
    (n k d : ℕ) (hd : 4*d ≤ n) :
    ∃ t ≤ k, n.choose t * g (k-t) * n^d ≤ k.choose t * (2^n * (4*d)^d * g d) := by
  by_cases h : d ≤ k
  · refine ⟨k-d, Nat.sub_le _ _, ?_⟩
    rw [Nat.sub_sub_self h, mul_right_comm, ← mul_assoc (k.choose (k-d))]
    exact Nat.mul_le_mul_right _ ((largeLayer h).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
  · refine ⟨k, le_rfl, ?_⟩
    rw [Nat.sub_self, gz, Nat.choose_self, one_mul, mul_one]
    exact (smallLayer (le_of_not_ge h) hd).trans (Nat.le_mul_of_pos_right _ (gp d))

end BlockSearch
