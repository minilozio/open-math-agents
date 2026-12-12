import Mathlib

-- Lozio
-- The arithmetic and finite sets of the triangular test, separated from
-- the chronological injection in Chronology.lean.
namespace Lozio.A067992
open Finset

/-- At most one unit of net deficit per low vertex, after counting arrivals
    before its first exit. -/
theorem square_budget (b : ℕ) (D : ℕ → ℤ) (K : ℕ → ℕ)
    (conserve : ∑ i ∈ Icc 1 b, D i = 0)
    (row : ∀ i ∈ Icc 1 b, (K i : ℤ) ≤ D i + 1) :
    ∑ i ∈ Icc 1 b, K i ≤ b := by
  have h := sum_le_sum row
  rw [sum_add_distrib, conserve] at h
  simp at h
  exact_mod_cast h

/-- The noncoprime cells of a Cartesian product. -/
def bad (X W : Finset ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ W).filter fun p => ¬ Nat.Coprime p.1 p.2

private theorem triangle_sum (L : ℕ) :
    2 * ∑ j ∈ range L, (j+1) = L*(L+1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

/-- If column j pays for every coprime triangular cell at that column,
    then all remaining cells must fit in the ambient set of bad pairs. -/
theorem triangular_count (X W : Finset ℕ) (b L : ℕ)
    (x w K : ℕ → ℕ)
    (hx : ∀ i ∈ range L, x i ∈ X)
    (hw : ∀ j ∈ range L, w j ∈ W)
    (bound : W ⊆ Icc 1 b)
    (xi : Set.InjOn x (range L : Set ℕ))
    (wi : Set.InjOn w (range L : Set ℕ))
    (budget : ∑ i ∈ Icc 1 b, K i ≤ b)
    (charge : ∀ j ∈ range L,
      ((range (j+1)).filter fun i => Nat.Coprime (x i) (w j)).card ≤ K (w j)) :
    L*(L+1) ≤ 2*(b + (bad X W).card) := by
  let B (j : ℕ) := (range (j+1)).filter fun i => ¬ Nat.Coprime (x i) (w j)
  have pay : ∑ j ∈ range L, K (w j) ≤ b := by
    rw [← sum_image wi]
    refine le_trans (sum_le_sum_of_subset ?_) budget
    exact image_subset_iff.mpr (fun i hi => bound (hw i hi))
  have unpaid : ∑ j ∈ range L, (B j).card ≤ (bad X W).card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun p => (x p.2, w p.1))
    · intro p hp
      obtain ⟨hj,hi⟩ := mem_sigma.mp hp
      obtain ⟨hlt, hn⟩ := mem_filter.mp hi
      have h : p.2 ∈ range L :=
        mem_range.mpr (by have := mem_range.mp hj; have := mem_range.mp hlt; omega)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx _ h, hw _ hj⟩, hn⟩
    · intro p hp q hq he
      obtain ⟨hpj,hpi⟩ := mem_sigma.mp hp
      obtain ⟨hqj,hqi⟩ := mem_sigma.mp hq
      have pj := mem_range.mp hpj
      have qj := mem_range.mp hqj
      have pi := mem_range.mp (mem_filter.mp hpi).1
      have qi := mem_range.mp (mem_filter.mp hqi).1
      have hfirst := wi hpj hqj (congrArg Prod.snd he)
      have hsecond := xi (mem_range.mpr (by omega : p.2 < L))
        (mem_range.mpr (by omega : q.2 < L)) (congrArg Prod.fst he)
      exact Sigma.ext hfirst (heq_of_eq hsecond)
  have all : ∑ j ∈ range L, (j+1) ≤ ∑ j ∈ range L, (K (w j) + (B j).card) := by
    refine sum_le_sum ?_
    intro j hj
    have h := card_filter_add_card_filter_not (s := range (j+1))
      (fun i => Nat.Coprime (x i) (w j))
    rw [card_range] at h
    exact le_trans h.ge (Nat.add_le_add_right (charge j hj) _)
  conv_rhs at all => rw [sum_add_distrib]
  rw [← triangle_sum]
  exact Nat.mul_le_mul_left 2 (all.trans (Nat.add_le_add pay unpaid))

/-- The first L-m rows suffice if each row has at most m noncoprime cells.
The input budget counts the coprime part of the upper triangle. -/
theorem row_exclusion (L m b : ℕ) (x w : ℕ → ℕ)
    (miss : ∀ i ∈ range L, ((range L).filter fun j =>
      ¬ Nat.Coprime (x i) (w j)).card ≤ m)
    (pay : ∑ j ∈ range L, ((range (j+1)).filter fun i =>
      Nat.Coprime (x i) (w j)).card ≤ b) :
    (L-m)*(L-m+1) ≤ 2*b := by
  let f (i j : ℕ) := if i ≤ j ∧ Nat.Coprime (x i) (w j) then 1 else (0 : ℕ)
  have col (j : ℕ) (hj : j ∈ range L) :
      ∑ i ∈ range L, f i j =
        ((range (j+1)).filter fun i => Nat.Coprime (x i) (w j)).card := by
    have eq : ((range L).filter fun i => i ≤ j ∧ Nat.Coprime (x i) (w j)) =
        (range (j+1)).filter fun i => Nat.Coprime (x i) (w j) := by
      ext i
      simp only [mem_filter, mem_range] at hj ⊢
      omega
    unfold f
    rw [← sum_filter, eq]
    simp
  have row (i : ℕ) (hi : i ∈ range (L-m)) :
      L-m-i ≤ ∑ j ∈ range L, f i j := by
    have hil : i ∈ range L := mem_range.mpr (by have := mem_range.mp hi; omega)
    have hsub : range L ⊆ range i ∪
        ((range L).filter fun j => ¬ Nat.Coprime (x i) (w j)) ∪
        ((range L).filter fun j => i ≤ j ∧ Nat.Coprime (x i) (w j)) := by
      intro j hj
      simp only [mem_union,mem_filter,hj,true_and,mem_range]
      by_cases hc : Nat.Coprime (x i) (w j) <;> simp [hc]
      omega
    have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (le_refl _)))
    rw [card_range,card_range] at hc
    have := miss i hil
    unfold f
    rw [← sum_filter]
    simp only [sum_const, smul_eq_mul, mul_one]
    omega
  have hh : ∑ i ∈ range (L-m), (L-m-i) ≤ b := by
    apply (sum_le_sum row).trans
    apply (sum_le_sum_of_subset (range_mono (Nat.sub_le L m))).trans
    rw [sum_comm, sum_congr rfl col]
    exact pay
  have rev : (∑ i ∈ range (L-m), (L-m-i)) = ∑ i ∈ range (L-m), (i+1) := by
    rw [← sum_range_reflect (fun i => i+1) (L-m)]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    omega
  rw [rev] at hh
  rw [← triangle_sum]
  exact Nat.mul_le_mul_left 2 hh

end Lozio.A067992
