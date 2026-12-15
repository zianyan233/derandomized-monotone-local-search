import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite set-inclusion covers, their composition, and the oracle obstruction. -/

namespace BlockSearch
open Finset
variable {α : Type*} [DecidableEq α]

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

/-- A binary split of the sample size that pays no ratio overhead. -/
theorem split {a b p q t : ℕ} (ht : t ≤ p + q) :
    ∃ i j : ℕ, i ≤ p ∧ j ≤ q ∧ i + j = t ∧
      (a.choose i * b.choose j) * (p + q).choose t ≤
        (a + b).choose t * (p.choose i * q.choose j) := by
  have hp := Nat.choose_pos ht
  rw [Nat.add_choose_eq] at hp
  obtain ⟨⟨i,j⟩, hm, hpos, hle⟩ := average (Finset.antidiagonal t)
    (fun x => a.choose x.1 * b.choose x.2)
    (fun x => p.choose x.1 * q.choose x.2) hp
  change 0 < p.choose i * q.choose j at hpos
  refine ⟨i, j, ?_, ?_, Finset.mem_antidiagonal.mp hm, ?_⟩
  · by_contra! h
    simp [Nat.choose_eq_zero_of_lt h] at hpos
  · by_contra! h
    simp [Nat.choose_eq_zero_of_lt h] at hpos
  · rw [Nat.add_choose_eq p, Nat.add_choose_eq a]
    exact hle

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
        _ = R'.card * (C.card + j*D) + R'.card * D := by ring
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
          _ = 2^m * (C.card + C.card) := by ring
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
    _ = _ := by unfold N; ring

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
      _ = (F.card*p.choose i) * (G.card*q.choose j) * (p+q).choose t := by ring
      _ ≤ (L*A.card.choose i) * (M*B.card.choose j) * (p+q).choose t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul cf cg)
      _ = L*M * ((A.card.choose i * B.card.choose j) * (p+q).choose t) := by ring
      _ ≤ L*M * ((A.card+B.card).choose t * (p.choose i * q.choose j)) :=
        Nat.mul_le_mul_left _ hr
      _ = _ := by ring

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

#print axioms BlockSearch.split
#print axioms BlockSearch.localCover
#print axioms BlockSearch.oneProfile
#print axioms BlockSearch.combine
#print axioms BlockSearch.rate
#print axioms BlockSearch.hiddenOracle
