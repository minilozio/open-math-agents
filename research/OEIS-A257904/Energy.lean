import OMAReductions.R_oeis_a257904_R1
import Mathlib

/-!
OEIS A257904, a split of negative difference coverage into two scalar estimates.
Lozio

Source https://oeis.org/A257904
Parent https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a257904.R1.lean

Include the initial difference and discard zero. With p rises and q falls,
the excess of twice the sum of rises over p(p+1) is nonnegative. The first
estimate asks for a small eventual upper bound on this excess. The second
asks for infinitely many high vertices relative to the sign imbalance.
Neither estimate is assumed to have been proved. A missing negative difference
contradicts these estimates by the distinctness and telescoping identities.
-/

namespace OMA.R_oeis_a257904_R1_H2_R1

open OMA.S_oeis_a257904 Finset

def H1 : Prop := ∀ a d : ℤ, 0 ≤ a → 0 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let S := ((range (n+1)).image (dSeq a d)).erase 0
    let P := S.filter (fun z => 0 < z)
    let p : ℤ := P.card
    32 * (2 * (∑ z ∈ P, z) - p*(p+1)) ≤ n

def H2 : Prop := ∀ a d : ℤ, 0 ≤ a → 0 ≤ d → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    let S := ((range (n+1)).image (dSeq a d)).erase 0
    let p : ℤ := (S.filter (fun z => 0 < z)).card
    let q : ℤ := (S.filter (fun z => ¬0 < z)).card
    (n:ℤ) ≤ 16 * (2 * aSeq a d n + (q+1)*(q+2) - p*(p+1))

lemma tri (s : Finset ℤ) (h : ∀ i ∈ s, 0 < i) :
    (s.card:ℤ)*((s.card:ℤ)+1) ≤ 2 * ∑ i ∈ s, i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.Nonempty
    · let m := s.max' he
      have hm : m ∈ s := s.max'_mem he
      have hbound := card_le_card (show s ⊆ Icc (1:ℤ) m from fun i hi =>
        mem_Icc.mpr ⟨by have := h i hi; omega, s.le_max' i hi⟩)
      simp only [Int.card_Icc] at hbound
      have hind := ih (s.erase m) (erase_ssubset hm) (fun i hi => h i (mem_of_mem_erase hi))
      have hc : (s.card:ℤ) = (s.erase m).card + (1:ℤ) := by
        exact_mod_cast (card_erase_add_one hm).symm
      have hs := sum_erase_add _ (fun i : ℤ => i) hm
      have : (s.card:ℤ) ≤ m := by have := h m hm; omega
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp he]

lemma telescope (a d : ℤ) (n : ℕ) :
    (∑ z ∈ ((range (n+1)).image (dSeq a d)).erase 0, z) = aSeq a d n - a + d := by
  have nozero (s : Finset ℤ) : (∑ z ∈ s.erase 0, z) = ∑ z ∈ s, z := by
    by_cases hz : 0 ∈ s
    · simpa only [add_zero] using sum_erase_add _ (fun z : ℤ => z) hz
    · rw [erase_eq_of_notMem hz]
  rw [nozero,sum_image (OMA.R_oeis_a257904_R1.d_inj a d).injOn,
    sum_range_succ']
  simp_rw [OMA.R_oeis_a257904_R1.d_succ, OMA.R_oeis_a257904_R1.d_zero]
  rw [sum_range_sub,OMA.R_oeis_a257904_R1.a_zero]

lemma missing (Q : Finset ℤ) (t : ℤ) (ht : t < 0) (ht' : t ∉ Q)
    (hQ : ∀ i ∈ Q, i < 0) :
    ((Q.card:ℤ)+1)*((Q.card:ℤ)+2) ≤ -2 * (∑ z ∈ Q, z) - 2*t := by
  let f : ℤ → ℤ := fun i => -i
  have hf : Function.Injective f := by intro i j h; exact neg_inj.mp h
  have hh := tri (image f (insert t Q)) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    change 0 < -i
    rcases mem_insert.mp hi with rfl | hi
    · omega
    · have := hQ i hi; omega)
  rw [card_image_of_injective _ hf,card_insert_of_notMem ht',sum_image hf.injOn,
    sum_insert ht'] at hh
  unfold f at hh
  rw [sum_neg_distrib] at hh
  push_cast at hh
  nlinarith

/-- The rise estimate alone would also settle the positive half of the parent. -/
lemma positive : H1 → OMA.R_oeis_a257904_R1.H1 := by
  intro h1 a d ha hd t ht
  by_contra hn
  push Not at hn
  obtain ⟨N,hN⟩ := h1 a d ha hd
  let n := N + (128*(a+t)).toNat + 1
  have he := hN n (by unfold n; omega)
  let S := ((range (n+1)).image (dSeq a d)).erase 0
  let P := S.filter (fun z => 0 < z)
  let Q := S.filter (fun z => ¬0 < z)
  let p : ℤ := P.card
  let q : ℤ := Q.card
  have hn' : 128*(a+t) < (n:ℤ) := by unfold n; omega
  have hcnt : (n:ℤ) ≤ p+q := by
    have hc : P.card + Q.card = S.card := card_filter_add_card_filter_not _
    have ht' : n ≤ S.card := by
      unfold S
      rw [card_erase_eq_ite,card_image_of_injective _ (OMA.R_oeis_a257904_R1.d_inj a d),card_range]
      split <;> omega
    unfold p q
    omega
  have hp : t ∉ P := by
    intro hh
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_erase.mp (mem_filter.mp hh).1).2
    exact hn i hi
  have hm := tri (insert t P) (by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ht
    · exact (mem_filter.mp hi).2)
  rw [card_insert_of_notMem hp,sum_insert hp] at hm
  push_cast at hm
  have hQ : ∀ j ∈ Q, j < 0 := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have := (mem_erase.mp hj).1
    change ¬0 < j at hj'
    omega
  have hq := tri (image (fun i : ℤ => -i) Q) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact neg_pos.mpr (hQ i hi))
  rw [card_image_of_injective _ neg_injective,sum_image neg_injective.injOn,sum_neg_distrib] at hq
  have hs : (∑ z ∈ P, z) + (∑ z ∈ Q, z) = aSeq a d n - a + d := by
    unfold P Q
    rw [sum_filter_add_sum_filter_not]
    exact telescope _ _ _
  change (p+1)*(p+1+1) ≤ 2*(t+∑ z ∈ P, z) at hm
  change q*(q+1) ≤ 2 * -(∑ z ∈ Q, z) at hq
  change 32 * (2 * (∑ z ∈ P, z) - p*(p+1)) ≤ n at he
  have hdiff : p ≤ q := by linarith
  have hnon : 0 ≤ p := by unfold p; omega
  have hsq := pow_le_pow_left₀ hnon hdiff 2
  have hfinal := OMA.R_oeis_a257904_R1.a_nonneg a d ha n
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a257904_R1.H2 := by
  intro h1 h2 a d ha hd t ht
  by_contra hn
  push Not at hn
  obtain ⟨N,hN⟩ := h1 a d ha hd
  obtain ⟨n,hbound,hs⟩ := h2 a d ha hd (N + (64*(a-t)).toNat + 1)
  have he := hN n (by omega)
  let S := ((range (n+1)).image (dSeq a d)).erase 0
  let P := S.filter (fun z => 0 < z)
  let Q := S.filter (fun z => ¬0 < z)
  let p : ℤ := P.card
  let q : ℤ := Q.card
  have hQ : ∀ j ∈ Q, j < 0 := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have := (mem_erase.mp hj).1
    change ¬0 < j at hj'
    omega
  have hm := missing Q t ht (by
    intro hh
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_erase.mp (mem_filter.mp hh).1).2
    exact hn i hi) hQ
  have hs' : (∑ z ∈ P, z) + (∑ z ∈ Q, z) = aSeq a d n - a + d := by
    unfold P Q
    rw [sum_filter_add_sum_filter_not]
    exact telescope _ _ _
  change (q+1)*(q+2) ≤ -2 * (∑ z ∈ Q, z) - 2*t at hm
  change 32 * (2 * (∑ z ∈ P, z) - p*(p+1)) ≤ n at he
  change (n:ℤ) ≤ 16 * (2 * aSeq a d n + (q+1)*(q+2) - p*(p+1)) at hs
  have hx : 64*(a-t) < (n:ℤ) := by omega
  linarith

end OMA.R_oeis_a257904_R1_H2_R1
