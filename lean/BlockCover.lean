module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega

/-! Greedy local covers and a finite hidden-oracle obstruction. -/

@[expose] public section

namespace BlockSearch
open Finset
variable {α : Type*} [DecidableEq α]

/-- Coverage of a residual collection R by admissible samples from C. -/
def Hits (R F : Finset (Finset α)) : Prop :=
  ∀ S ∈ R, ∃ X ∈ F, X ⊆ S

def leftOver (R : Finset (Finset α)) (X : Finset α) :=
  R.filter fun S => ¬ X ⊆ S

/-- Double counting gives a sample covering at least the mean. -/
theorem step {C R : Finset (Finset α)} {D : ℕ} (hc : C.Nonempty)
    (deg : ∀ S ∈ R, (C.filter fun X => X ⊆ S).card = D) :
    ∃ X ∈ C, (leftOver R X).card * C.card + R.card * D ≤ R.card * C.card := by
  let w := fun X : Finset α => (R.filter fun S => X ⊆ S).card
  have pairs : ∑ X ∈ C, w X = R.card * D := by
    calc
      _ = ∑ X ∈ C, ∑ S ∈ R, if X ⊆ S then 1 else 0 := by simp [w]
      _ = ∑ S ∈ R, ∑ X ∈ C, if X ⊆ S then 1 else 0 := Finset.sum_comm
      _ = ∑ _S ∈ R, D := by
        apply Finset.sum_congr rfl
        intro S hS
        simpa using deg S hS
      _ = _ := by simp
  obtain ⟨X,hX,hmax⟩ := Finset.exists_max_image C w hc
  have hh : R.card * D ≤ w X * C.card := by
    rw [← pairs]
    simpa [mul_comm] using Finset.sum_le_sum hmax
  refine ⟨X, hX, ?_⟩
  have hs : (leftOver R X).card + w X = R.card := by
    rw [add_comm]
    exact card_filter_add_card_filter_not (fun S => X ⊆ S)
  calc
    _ ≤ (leftOver R X).card * C.card + w X * C.card := Nat.add_le_add_left hh _
    _ = _ := by rw [← add_mul, hs]

/-- After j choices, r survivors require at least r * (N + jD) initial incidences
    with multiplicity N. This linear inequality suffices to halve the remainder. -/
theorem batch {C R : Finset (Finset α)} {D : ℕ} (hc : C.Nonempty)
    (deg : ∀ S ∈ R, (C.filter fun X => X ⊆ S).card = D) (j : ℕ) :
    ∃ F R' : Finset (Finset α), F ⊆ C ∧ F.card ≤ j ∧ R' ⊆ R ∧
      R'.card * (C.card + j*D) ≤ R.card * C.card ∧
      ∀ S ∈ R, S ∈ R' ∨ ∃ X ∈ F, X ⊆ S := by
  induction j generalizing R with
  | zero => exact ⟨∅, R, by simp, by simp, Subset.rfl, by simp,
      fun _ h => Or.inl h⟩
  | succ j ih =>
    obtain ⟨X,hX,hstep⟩ := step hc deg
    have sub : leftOver R X ⊆ R := filter_subset _ _
    obtain ⟨F,R',hF,hj,hr,hb,hh⟩ := ih (R := leftOver R X) (fun S hs => deg S (sub hs))
    refine ⟨insert X F, R', insert_subset hX hF, (card_insert_le X F).trans (by omega),
      hr.trans sub, ?_, ?_⟩
    · have hm := Nat.mul_le_mul_right D (card_le_card (hr.trans sub))
      calc
        _ = R'.card * (C.card + j*D) + R'.card * D := by
          rw [Nat.succ_mul, ← Nat.add_assoc, Nat.mul_add]
        _ ≤ _ := (Nat.add_le_add hb hm).trans hstep
    · intro S hs
      by_cases hx : X ⊆ S
      · exact .inr ⟨X, mem_insert_self _ _, hx⟩
      rcases hh S (mem_filter.mpr ⟨hs,hx⟩) with h|⟨Y,hy,hs'⟩
      · exact .inl h
      · exact .inr ⟨Y, mem_insert_of_mem hy, hs'⟩

theorem phases {C R : Finset (Finset α)} {D m q : ℕ} (hc : C.Nonempty)
    (deg : ∀ S ∈ R, (C.filter fun X => X ⊆ S).card = D)
    (hq : C.card ≤ q*D) (hm : R.card < 2^m) :
    ∃ F ⊆ C, F.card ≤ m*q ∧ Hits R F := by
  induction m generalizing R with
  | zero =>
    have hz : R = ∅ := card_eq_zero.mp (by simpa using hm)
    exact ⟨∅, by simp, by simp, by simp [Hits, hz]⟩
  | succ m ih =>
    obtain ⟨F,R',hF,hq',hr,hb,hh⟩ := batch hc deg q
    have half : R'.card < 2^m := by
      by_contra! h
      have bad : 2^(m+1) * C.card ≤ R.card * C.card := by
        calc
          _ = 2^m * (C.card + C.card) := by
            rw [pow_succ, Nat.mul_assoc, two_mul]
          _ ≤ _ := (Nat.mul_le_mul h (Nat.add_le_add_left hq C.card)).trans hb
      exact (Nat.mul_lt_mul_of_pos_right hm (card_pos.mpr hc)).not_ge bad
    obtain ⟨G,hG,hg,hits⟩ := ih (R := R') (fun S hs => deg S (hr hs)) half
    refine ⟨F ∪ G, union_subset hF hG, (card_union_le F G).trans ?_, ?_⟩
    · rw [Nat.succ_mul, add_comm]
      exact Nat.add_le_add hg hq'
    · intro S hs
      rcases hh S hs with h|⟨X,hx,hhx⟩
      · obtain ⟨Y,hy,hhy⟩ := hits S h
        exact ⟨Y, mem_union_right _ hy, hhy⟩
      · exact ⟨X, mem_union_left _ hx, hhx⟩

/-- Layers with a uniform multiplicative loss L over their fractional covers. -/
def Good (A : Finset α) (L : ℕ) : Prop :=
  ∀ k t : ℕ, k ≤ A.card → t ≤ k →
    ∃ F ⊆ A.powersetCard t, Hits (A.powersetCard k) F ∧
      F.card * k.choose t ≤ L * A.card.choose t

theorem localCover (A : Finset α) : Good A (2 * (A.card + 1)) := by
  intro k t hk ht
  let N := A.card.choose t
  let D := k.choose t
  let q := N / D + 1
  have hd : 0 < D := Nat.choose_pos ht
  have hn : D ≤ N := Nat.choose_le_choose t hk
  have hc : (A.powersetCard t).Nonempty := by
    rw [← card_pos, card_powersetCard]
    exact hd.trans_le hn
  have deg : ∀ S ∈ A.powersetCard k, ((A.powersetCard t).filter fun X => X ⊆ S).card = D := by
    intro S hs
    obtain ⟨hsA, hsk⟩ := mem_powersetCard.mp hs
    have h : ((A.powersetCard t).filter fun X => X ⊆ S) = S.powersetCard t := by
      ext X
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hsA,h.2⟩,h.1⟩⟩
    rw [h, card_powersetCard, hsk]
  have hq : (A.powersetCard t).card ≤ q*D := by
    rw [card_powersetCard, mul_comm]
    exact (Nat.lt_mul_div_succ N hd).le
  have hm : (A.powersetCard k).card < 2^(A.card+1) := by
    rw [card_powersetCard, pow_succ]
    have hp : 0 < 2^A.card := Nat.two_pow_pos _
    exact (Nat.choose_le_two_pow _ _).trans_lt (by omega)
  obtain ⟨F,hF,hsize,hh⟩ := phases hc deg hq hm
  have cost : q*D ≤ 2*N := by
    unfold q
    rw [add_mul, one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self N D) hn
  refine ⟨F,hF,hh,?_⟩
  calc
    _ ≤ ((A.card + 1)*q)*D := Nat.mul_le_mul_right D hsize
    _ = (A.card + 1)*(q*D) := mul_assoc _ _ _
    _ ≤ (A.card + 1)*(2*N) := Nat.mul_le_mul_left _ cost
    _ = _ := by unfold N; ac_rfl

/-- Any short list of first arguments admits a witness and at least half a
    universe of marked seeds, invisible simultaneously in every channel. -/
theorem hiddenOracle (E : Finset α) (Q : Finset (Finset α))
    (valid : Q ⊆ E.powerset) (few : 2 * Q.card < 2^E.card) :
    ∃ W ∈ E.powerset, ∃ M ⊆ E.powerset, 2^E.card ≤ 2*M.card ∧
      ∀ s ∈ Q, s ≠ W ∧ s ∉ M := by
  let M := E.powerset \ Q
  have hcard : M.card = 2^E.card - Q.card := by
    rw [show M = _ from rfl, card_sdiff_of_subset valid, card_powerset]
  obtain ⟨W,hW⟩ := card_pos.mp (show 0 < M.card by omega)
  refine ⟨W,(mem_sdiff.mp hW).1,M,sdiff_subset,by omega,?_⟩
  intro s hs
  exact ⟨fun eq => (mem_sdiff.mp hW).2 (eq ▸ hs), fun hm => (mem_sdiff.mp hm).2 hs⟩

end BlockSearch
