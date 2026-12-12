import Bounds
/-!
Uniform finite tests for each prescribed difference of OEIS A257904.
Lozio
-/
open OMA.S_oeis_a257904 OMA.R_oeis_a257904_R1 Finset
namespace Lozio

lemma take_le (a d : ℤ) (k : ℕ) (v : ℤ)
    (hv : 1 ≤ v)
    (ha : ∀ i ≤ k, aSeq a d i ≠ v)
    (hd : ∀ i ≤ k, dSeq a d i ≠ v - aSeq a d k) :
    aSeq a d (k+1) ≤ v := by
  obtain ⟨m, hm, _, _, _, h⟩ := step_spec a d k
  have := h (v-1).toNat (by
    intro i hi he
    exact hd i hi (by omega)) (by
    intro i hi he
    exact ha i hi (by omega))
  omega

lemma delta_ne (a d : ℤ) (k : ℕ) : dSeq a d (k+1) ≠ 0 := by
  rw [d_succ]
  have := a_fresh a d k k le_rfl
  omega

/-- Any initial difference outside the reference prefix is inert. -/
theorem shadow_d (a d : ℤ) (n : ℕ) (hd : ∀ i ≤ n, dSeq a 0 i ≠ d) :
    ∀ i ≤ n, aSeq a d i = aSeq a 0 i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [a_zero, a_zero]
    | succ k =>
      have he : ∀ j ≤ k, aSeq a d j = aSeq a 0 j :=
        fun j hj => ih j (by omega) (by omega)
      have hd' : ∀ j < k, dSeq a d (j+1) = dSeq a 0 (j+1) := by
        intro j hj
        rw [d_succ,d_succ,he j (by omega),he (j+1) (by omega)]
      apply le_antisymm
      · apply take_le _ _ _ _ (a_pos _ _ _)
        · intro j hj
          rw [he j hj]
          exact a_fresh _ _ _ _ hj
        · intro j hj
          rw [he k le_rfl, ← d_succ]
          cases j with
          | zero =>
            rw [d_zero]
            exact (hd (k+1) hi).symm
          | succ j =>
            rw [hd' j (by omega)]
            exact d_fresh _ _ _ _ hj
      · apply take_le _ _ _ _ (a_pos _ _ _)
        · intro j hj
          rw [← he j hj]
          exact a_fresh _ _ _ _ hj
        · intro j hj
          rw [← he k le_rfl, ← d_succ]
          cases j with
          | zero => rw [d_zero]; exact (delta_ne _ _ _).symm
          | succ j =>
            rw [← hd' j (by omega)]
            exact d_fresh _ _ _ _ hj

lemma first_one (a d : ℤ) (ha : 1 < a) (hd : 0 ≤ d) :
    aSeq a d 1 = 1 := by
  apply le_antisymm _ (a_pos a d 0)
  apply take_le _ _ _ _ le_rfl
  · intro j hj
    have : j = 0 := by omega
    rw [this,a_zero]
    omega
  · intro j hj
    have : j = 0 := by omega
    rw [this,a_zero,d_zero]
    omega

/-- A sufficiently large starting vertex leaves a single inert negative
difference after the first move. Drop that move and restart at vertex 1. -/
theorem shadow_a (a d : ℤ) (hd : 0 ≤ d) (n : ℕ) (ha : 1 < a)
    (hu : ∀ i ≤ n, aSeq 1 d i ≠ a) (hv : ∀ i ≤ n, dSeq 1 d i ≠ 1-a) :
    ∀ i ≤ n, aSeq a d (i+1) = aSeq 1 d i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [first_one a d (by omega) hd,a_zero]
    | succ k =>
      have he : ∀ j ≤ k, aSeq a d (j+1) = aSeq 1 d j :=
        fun j hj => ih j (by omega) (by omega)
      have hd' : ∀ j < k, dSeq a d (j+1+1) = dSeq 1 d (j+1) := by
        intro j hj
        rw [d_succ,d_succ,he j (by omega),he (j+1) (by omega)]
      apply le_antisymm
      · apply take_le _ _ _ _ (a_pos _ _ _)
        · intro j hj
          cases j with
          | zero =>
            rw [a_zero]
            exact (hu (k+1) hi).symm
          | succ j =>
            rw [he j (by omega)]
            exact a_fresh _ _ _ _ (by omega)
        · intro j hj
          rw [he k le_rfl,← d_succ]
          cases j with
          | zero =>
            have hf := d_fresh 1 d k 0 (by omega)
            rw [d_zero] at hf ⊢
            exact hf
          | succ j =>
            cases j with
            | zero =>
              rw [d_succ,a_zero,first_one a d ha hd]
              exact (hv (k+1) hi).symm
            | succ j =>
              rw [hd' j (by omega)]
              exact d_fresh _ _ _ _ (by omega)
      · apply take_le _ _ _ _ (a_pos _ _ _)
        · intro j hj
          rw [← he j hj]
          exact a_fresh _ _ _ _ (by omega)
        · intro j hj
          rw [← he k le_rfl,← d_succ]
          cases j with
          | zero =>
            have hf := d_fresh a d (k+1) 0 (by omega)
            rw [d_zero] at hf ⊢
            exact hf
          | succ j =>
            rw [← hd' j (by omega)]
            exact d_fresh _ _ _ _ (by omega)

def Hit (a d t : ℤ) (n : ℕ) : Prop := ∃ i ≤ n, dSeq a d i = t

lemma Hit.mono {a d t : ℤ} {n m : ℕ} (h : Hit a d t n) (hle : n ≤ m) : Hit a d t m := by
  obtain ⟨i,hi,hi'⟩ := h
  exact ⟨i,hi.trans hle,hi'⟩

theorem transfer_d {a d t : ℤ} {n : ℕ} (ht : t ≠ 0) (h : Hit a 0 t n)
    (hd : ∀ i ≤ n, dSeq a 0 i ≠ d) : Hit a d t n := by
  obtain ⟨i,hi,hi'⟩ := h
  cases i with
  | zero => rw [d_zero] at hi'; omega
  | succ i =>
    have he := shadow_d a d n hd
    refine ⟨i+1,hi,?_⟩
    rw [d_succ,he _ hi,he i (by omega),← d_succ]
    exact hi'

theorem transfer_a {a d t : ℤ} {n : ℕ} (hd : 0 ≤ d) (ha : 1 < a) (h : Hit 1 d t n)
    (hu : ∀ i ≤ n, aSeq 1 d i ≠ a) (hv : ∀ i ≤ n, dSeq 1 d i ≠ 1-a) : Hit a d t (n+1) := by
  obtain ⟨i,hi,hi'⟩ := h
  cases i with
  | zero =>
    rw [d_zero] at hi'
    exact ⟨0,by omega,by rw [d_zero,hi']⟩
  | succ i =>
    have he := shadow_a a d hd n ha hu hv
    refine ⟨i+1+1,by omega,?_⟩
    rw [d_succ,he _ hi,he i (by omega),← d_succ]
    exact hi'

theorem high_d {a d t : ℤ} {n : ℕ} (ht : t ≠ 0) (ha : 0 ≤ a) (h : Hit a 0 t n)
    (hd : 2*(n:ℤ)+1 < d) : Hit a d t n := by
  apply transfer_d ht h
  intro i hi
  cases i with
  | zero => rw [d_zero]; omega
  | succ i =>
    rw [d_succ]
    have := upper a 0 i
    have := a_nonneg a 0 ha i
    omega

theorem high_a {a d t : ℤ} {n : ℕ} (hd : 0 ≤ d) (h : Hit 1 d t n)
    (ha : 2*(n:ℤ)+1 < a) : Hit a d t (n+1) := by
  apply transfer_a hd (by omega) h
  · intro i hi
    cases i with
    | zero => rw [a_zero]; omega
    | succ i => have := upper 1 d i; omega
  · intro i hi
    cases i with
    | zero => rw [d_zero]; omega
    | succ i =>
      rw [d_succ]
      have := a_pos 1 d i
      cases i with
      | zero => rw [a_zero]; omega
      | succ i => have := upper 1 d i; omega

def Rectangle (t : ℤ) (b : ℤ) (n : ℕ) : Prop :=
  ∀ a d : ℤ, 0 ≤ a → a ≤ b → 0 ≤ d → d ≤ b → Hit a d t n

theorem certify {t : ℤ} (ht : t ≠ 0) {n : ℕ}
    (h : Rectangle t (2*(n:ℤ)+1) n) :
    ∀ a d, 0 ≤ a → 0 ≤ d → Hit a d t (n+1) := by
  intro a d ha hd
  have ha' (x : ℤ) (hx : 0 ≤ x) (hb : x ≤ 2*(n:ℤ)+1) : Hit x d t n := by
    rcases le_or_gt d (2*(n:ℤ)+1) with hl | hh
    · exact h x d hx hb hd hl
    · exact high_d ht hx (h x 0 hx hb le_rfl (by omega)) hh
  rcases le_or_gt a (2*(n:ℤ)+1) with hl | hh
  · exact (ha' a ha hl).mono (by omega)
  · exact high_a hd (ha' 1 (by omega) (by omega)) hh

theorem finite_box {t : ℤ} (h : ∀ a d, 0 ≤ a → 0 ≤ d → ∃ i, dSeq a d i = t)
    (b : ℤ) : ∃ n, Rectangle t b n := by
  classical
  let S := (Icc (0:ℤ) b) ×ˢ (Icc (0:ℤ) b)
  have he : ∀ x : (ℤ × ℤ), ∃ k : ℕ, x ∈ S → dSeq x.1 x.2 k = t := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨h1,h2⟩ := mem_product.mp hx
      obtain ⟨i,hi⟩ := h x.1 x.2 (mem_Icc.mp h1).1 (mem_Icc.mp h2).1
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun h => False.elim (hx h)⟩
  choose f hf using he
  refine ⟨S.sup f,?_⟩
  intro a d ha hab hd hdb
  have hx : (a,d) ∈ S := mem_product.mpr ⟨mem_Icc.mpr ⟨ha,hab⟩,mem_Icc.mpr ⟨hd,hdb⟩⟩
  exact ⟨f (a,d),le_sup hx,hf (a,d) hx⟩

theorem uniform_iff (t : ℤ) (ht : t ≠ 0) :
    (∀ a d, 0 ≤ a → 0 ≤ d → ∃ i, dSeq a d i = t) ↔
      ∃ n : ℕ, Rectangle t (2*(n:ℤ)+1) n := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := h 1 0 (by omega) le_rfl
    obtain ⟨j,hj⟩ := finite_box h (2*(i:ℤ)+1)
    obtain ⟨k,hk⟩ := finite_box h (2*(j:ℤ)+1)
    refine ⟨i+j+k+1,?_⟩
    intro a d ha _ hd _
    by_cases h1 : 2*(i:ℤ)+1 < a ∧ 2*(i:ℤ)+1 < d
    · have h0 : Hit 1 0 t i := ⟨i,le_rfl,hi⟩
      exact (high_a hd (high_d ht (by omega) h0 h1.2) h1.1).mono (by omega)
    by_cases h2 : a ≤ 2*(j:ℤ)+1 ∧ d ≤ 2*(j:ℤ)+1
    · exact (hk a d ha h2.1 hd h2.2).mono (by omega)
    by_cases h3 : a ≤ 2*(i:ℤ)+1 ∧ d ≤ 2*(i:ℤ)+1
    · exact (hj a d ha h3.1 hd h3.2).mono (by omega)
    by_cases h4 : 2*(i:ℤ)+1 < a
    · have h' := hj 1 d (by omega) (by omega) hd (by omega)
      exact (high_a hd h' (show 2*(j:ℤ)+1 < a by omega)).mono (by omega)
    · have h' := hj a 0 ha (by omega) le_rfl (by omega)
      exact (high_d ht ha h' (show 2*(j:ℤ)+1 < d by omega)).mono (by omega)
  · rintro ⟨n,h⟩ a d ha hd
    obtain ⟨i,_,hi⟩ := certify ht h a d ha hd
    exact ⟨i,hi⟩

end Lozio
