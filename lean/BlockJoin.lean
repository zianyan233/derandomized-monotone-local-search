module

public import BlockSplit
public import BlockCover
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Choose
import Lean.Elab.Tactic.Omega

/-! Combination of two local covers at a specified target profile and globally. -/

public section

namespace BlockSearch
open Finset
variable {α : Type*} [DecidableEq α]

/-- One fixed target profile, with both the actual family and the output count
    of the Cartesian product controlled by the same ratio. -/
theorem oneProfile {A B : Finset α} {L M p q t : ℕ} (h : Disjoint A B)
    (ha : Good A L) (hb : Good B M) (hp : p ≤ A.card) (hq : q ≤ B.card)
    (ht : t ≤ p + q) :
    ∃ H ⊆ (A ∪ B).powersetCard t,
      (∀ S ∈ A.powersetCard p, ∀ T ∈ B.powersetCard q, ∃ Z ∈ H, Z ⊆ S ∪ T) ∧
      H.card * (p+q).choose t ≤ (L*M) * (A.card+B.card).choose t := by
  obtain ⟨i,j,hi,hj,hij,hr⟩ := split (a := A.card) (b := B.card) ht
  obtain ⟨F,hF,hf,cf⟩ := ha p i hp hi
  obtain ⟨G,hG,hg,cg⟩ := hb q j hq hj
  let H := (F ×ˢ G).image fun x => x.1 ∪ x.2
  refine ⟨H,?_,?_,?_⟩
  · intro Z hz
    obtain ⟨⟨X,Y⟩,hxy,rfl⟩ := mem_image.mp hz
    obtain ⟨hx, hxi⟩ := mem_powersetCard.mp (hF (mem_product.mp hxy).1)
    obtain ⟨hy, hyj⟩ := mem_powersetCard.mp (hG (mem_product.mp hxy).2)
    refine mem_powersetCard.mpr ⟨union_subset_union hx hy, ?_⟩
    change (X ∪ Y).card = t
    rw [card_union_of_disjoint (Disjoint.mono hx hy h), hxi, hyj, hij]
  · intro S hs T ht'
    obtain ⟨X,hX,hxs⟩ := hf S hs
    obtain ⟨Y,hY,hyt⟩ := hg T ht'
    exact ⟨X ∪ Y, mem_image.mpr ⟨(X,Y),mk_mem_product hX hY,rfl⟩,
      union_subset_union hxs hyt⟩
  · have hcard : H.card ≤ F.card * G.card := card_image_le.trans (card_product F G).le
    have denom := Nat.mul_pos (Nat.choose_pos hi) (Nat.choose_pos hj)
    apply Nat.le_of_mul_le_mul_right _ denom
    calc
      _ ≤ (F.card*G.card) * (p+q).choose t * (p.choose i*q.choose j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)
      _ = (F.card*p.choose i) * (G.card*q.choose j) * (p+q).choose t := by ac_rfl
      _ ≤ (L*A.card.choose i) * (M*B.card.choose j) * (p+q).choose t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul cf cg)
      _ = L*M * ((A.card.choose i * B.card.choose j) * (p+q).choose t) := by ac_rfl
      _ ≤ L*M * ((A.card+B.card).choose t * (p.choose i * q.choose j)) :=
        Nat.mul_le_mul_left _ hr
      _ = _ := by ac_rfl

/-- Joining two covers costs just the number of candidate target splits.
    This lemma iterates with a constant number of blocks. -/
theorem combine {A B : Finset α} {L M : ℕ} (h : Disjoint A B)
    (ha : Good A L) (hb : Good B M) : Good (A ∪ B) ((A.card + 1) * (L*M)) := by
  classical
  intro k t _ ht
  let I := (range (A.card + 1)).filter (fun p => p ≤ k ∧ k - p ≤ B.card)
  have ex : ∀ p : ℕ, ∃ H : Finset (Finset α), p ∈ I →
      H ⊆ (A ∪ B).powersetCard t ∧
      (∀ S ∈ A.powersetCard p, ∀ T ∈ B.powersetCard (k-p), ∃ Z ∈ H, Z ⊆ S ∪ T) ∧
      H.card * k.choose t ≤ L*M * (A.card+B.card).choose t := by
    intro p
    by_cases hp : p ∈ I
    · obtain ⟨hr,hpk,hpb⟩ := mem_filter.mp hp
      have hpa := Nat.le_of_lt_succ (mem_range.mp hr)
      have he := Nat.add_sub_of_le hpk
      obtain ⟨H,hs,hh,hc⟩ := oneProfile h ha hb hpa hpb (ht.trans he.ge)
      rw [he] at hc
      exact ⟨H,fun _ => ⟨hs,hh,hc⟩⟩
    · exact ⟨∅, fun hpi => False.elim (hp hpi)⟩
  choose F hf using ex
  refine ⟨I.biUnion F, ?_, ?_, ?_⟩
  · intro X hx
    obtain ⟨p,hp,hx'⟩ := mem_biUnion.mp hx
    exact (hf p hp).1 hx'
  · intro S hs
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    have he : S ∩ A ∪ S ∩ B = S := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]
    have hc : (S ∩ A).card + (S ∩ B).card = k := by
      rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right h),
          he, hcard]
    have hleft : (S ∩ A).card ≤ A.card := card_le_card inter_subset_right
    have hright : (S ∩ B).card ≤ B.card := card_le_card inter_subset_right
    have hi : (S ∩ A).card ∈ I :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
    obtain ⟨Z,hZ,hz⟩ := (hf _ hi).2.1 (S ∩ A)
      (mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩) (S ∩ B)
      (mem_powersetCard.mpr ⟨inter_subset_right,by omega⟩)
    rw [he] at hz
    exact ⟨Z,mem_biUnion.mpr ⟨_,hi,hZ⟩,hz⟩
  · have hi : I.card ≤ A.card+1 := (card_le_card (filter_subset _ _)).trans (card_range _).le
    rw [card_union_of_disjoint h]
    calc
      _ ≤ (∑ p ∈ I, (F p).card) * k.choose t := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ p ∈ I, (F p).card * k.choose t := Finset.sum_mul _ _ _
      _ ≤ ∑ _p ∈ I, L*M * (A.card+B.card).choose t := sum_le_sum fun p hp => (hf p hp).2.2
      _ = I.card * (L*M * (A.card+B.card).choose t) := by simp
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi)

end BlockSearch
