module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.ByContra

/-! Pascal convolution and a lossless choice of split. -/

public section

namespace BlockSearch
open Finset

/-- Cross-multiplied weighted averaging. Terms of zero weight need no special convention. -/
theorem average {ι : Type*} (S : Finset ι) (A B : ι → ℕ)
    (h : 0 < ∑ i ∈ S, B i) :
    ∃ i ∈ S, 0 < B i ∧ A i * (∑ j ∈ S, B j) ≤ (∑ j ∈ S, A j) * B i := by
  obtain ⟨i, hi, hip⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  by_contra! hn
  have bad := Finset.sum_lt_sum (s := S)
    (f := fun j => (∑ l ∈ S, A l) * B j)
    (g := fun j => A j * (∑ l ∈ S, B l))
    (fun j hj => by
      by_cases hb : B j = 0
      · simp [hb]
      · exact (hn j hj (Nat.pos_of_ne_zero hb)).le)
    ⟨i, hi, hn i hi (Nat.pos_of_ne_zero hip)⟩
  rw [← Finset.mul_sum, ← Finset.sum_mul] at bad
  exact lt_irrefl _ bad

/-- Vandermonde by Pascal's rule. The elementary proof avoids polynomial-algebra imports. -/
private theorem splitCount (a b t : ℕ) :
    (a + b).choose t = ∑ ij ∈ Finset.antidiagonal t, a.choose ij.1 * b.choose ij.2 := by
  induction a generalizing t with
  | zero =>
    cases t with
    | zero => simp
    | succ t =>
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp
  | succ a ih =>
    cases t with
    | zero => simp
    | succ t =>
      rw [Nat.succ_add, Nat.choose_succ_succ, ih t, ih (Nat.succ t)]
      simp only [Nat.succ_eq_add_one, Finset.Nat.sum_antidiagonal_succ, Nat.choose_succ_succ',
        Nat.add_mul, Finset.sum_add_distrib, Nat.choose_zero_right, Nat.one_mul]
      ac_rfl

/-- A binary split of the sample size that pays no ratio overhead. -/
theorem split {a b p q t : ℕ} (ht : t ≤ p + q) :
    ∃ i j : ℕ, i ≤ p ∧ j ≤ q ∧ i + j = t ∧
      (a.choose i * b.choose j) * (p + q).choose t ≤
        (a + b).choose t * (p.choose i * q.choose j) := by
  have hp := Nat.choose_pos ht
  rw [splitCount] at hp
  obtain ⟨⟨i,j⟩, hm, hpos, hle⟩ := average (Finset.antidiagonal t)
    (fun x => a.choose x.1 * b.choose x.2)
    (fun x => p.choose x.1 * q.choose x.2) hp
  change 0 < p.choose i * q.choose j at hpos
  refine ⟨i, j, ?_, ?_, Finset.mem_antidiagonal.mp hm, ?_⟩
  · by_contra! h
    simp [Nat.choose_eq_zero_of_lt h] at hpos
  · by_contra! h
    simp [Nat.choose_eq_zero_of_lt h] at hpos
  · rw [splitCount p, splitCount a]
    exact hle

end BlockSearch
