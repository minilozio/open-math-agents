import Uniform
/-! Counting only positive blockers improves the lower density
of the positive magnitudes in OEIS A257904. Lozio -/
open OMA.S_oeis_a257904 OMA.R_oeis_a257904_R1 Finset
namespace Lozio
variable (a d : ℤ)
local notation "A" => aSeq a d
local notation "D" => dSeq a d

theorem rise_bound (ha : 0 ≤ a) (n i : ℕ) (hi : i < n) :
    D (i+1) ≤ (i:ℤ) + (up a d n).card + 1 := by
  let V := (range i).image (fun j => A j - A i)
  let P := (up a d n).image (fun j => D (j+1))
  have cov : Icc (1:ℤ) (D (i+1)) ⊆ V ∪ insert d P := by
    intro t ht
    obtain ⟨hl,hu⟩ := mem_Icc.mp ht
    have mem (j : ℕ) (hj : j ≤ i+1) (he : D j = t) : t ∈ insert d P := by
      cases j with
      | zero => rw [d_zero] at he; exact mem_insert.mpr (Or.inl he.symm)
      | succ j =>
        exact mem_insert.mpr (Or.inr (mem_image.mpr
          ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,he⟩))
    by_contra hn
    rw [mem_union] at hn
    have hpos := a_nonneg a d ha i
    have he := take_le a d i (A i + t) (by omega) (by
      intro j hj he
      have hji : j < i := by
        have hne : j ≠ i := by intro h; subst j; omega
        omega
      exact hn (Or.inl (mem_image.mpr ⟨j,mem_range.mpr hji,by omega⟩))) (by
      intro j hj he
      exact hn (Or.inr (mem j (by omega) (by omega))))
    exact hn (Or.inr (mem (i+1) le_rfl (by rw [d_succ] at hu ⊢; omega)))
  have hcard := (card_le_card cov).trans (card_union_le _ _)
  have hv : V.card ≤ i := card_image_le.trans (card_range i).le
  have hp : (insert d P).card ≤ (up a d n).card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  rw [Int.card_Icc] at hcard
  omega

theorem rise_count (ha : 0 ≤ a) (n : ℕ) :
    (n:ℤ)*(n+1) ≤ (4*(n:ℤ)+2)*(up a d n).card + 2*a := by
  let U := up a d n
  let B := down a d n
  have ht := tri_map U (fun i => (n:ℤ)-i) (by intro i j h; dsimp at h; omega) (by
    intro i hi
    have := mem_range.mp (mem_filter.mp hi).1
    omega)
  have hn := tri_map B (fun i => - D (i+1)) (by
    intro i j h
    exact Nat.succ.inj (d_inj a d (neg_inj.mp h))) (by
    intro i hi
    have hz : ¬0 < D (i+1) := (mem_filter.mp hi).2
    have := delta_ne a d i
    omega)
  have hp : (∑ i ∈ U, D (i+1)) + (∑ i ∈ U, ((n:ℤ)-i)) ≤
      U.card*((n:ℤ)+U.card+1) := by
    rw [← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    have := rise_bound a d ha n i (mem_range.mp (mem_filter.mp hi).1)
    unfold U
    omega
  have hs : (∑ i ∈ U, D (i+1)) + (∑ i ∈ B, D (i+1)) = A n - a := by
    unfold U B up down
    rw [sum_filter_add_sum_filter_not]
    simp_rw [d_succ]
    rw [sum_range_sub,a_zero]
  rw [sum_neg_distrib] at hn
  have hcount : (B.card:ℤ) = n - (U.card:ℤ) := by
    unfold U B
    have := signs a d n
    omega
  rw [hcount] at hn
  have := a_nonneg a d ha n
  unfold U at *
  nlinarith

theorem early_vertex (ha : 0 ≤ a) (hd : 0 ≤ d) (n : ℕ) (m : ℤ)
    (hm : 1 ≤ m) (h : 8*m+a ≤ (n:ℤ)) : ∃ i ≤ n, A i = m := by
  by_contra hmiss
  push Not at hmiss
  have hp := missing_up a d ha hd n m hm hmiss
  have hc := rise_count a d ha n
  nlinarith [mul_nonneg (show 0 ≤ (n:ℤ)+1 by omega)
    (show 0 ≤ (n:ℤ)-4*(up a d n).card-2 by omega)]

/-- The first m rises all have size at most 5m+a, giving lower density
at least 1/5 among the positive magnitudes. -/
theorem rise_density (ha : 0 ≤ a) (m : ℤ) (hm : 1 ≤ m) :
    ∃ S : Finset ℤ, (S.card:ℤ) = m ∧
      ∀ x ∈ S, 1 ≤ x ∧ x ≤ 5*m+a ∧ ∃ i : ℕ, (i:ℤ) < 4*m+a ∧ D (i+1) = x := by
  classical
  let b := (4*m+a).toNat
  have hb : (b:ℤ) = 4*m+a := by unfold b; omega
  have hbig : m ≤ ((up a d b).card:ℤ) := by
    by_contra h
    have hc := rise_count a d ha b
    nlinarith [mul_nonneg (show 0 ≤ (b:ℤ)+1 by omega)
      (show 0 ≤ (b:ℤ)-4*(up a d b).card-2 by omega)]
  have he : ∃ n : ℕ, m ≤ ((up a d n).card:ℤ) := ⟨b,hbig⟩
  let n := Nat.find he
  have hn : n ≤ b := Nat.find_min' he hbig
  have hmin : m ≤ ((up a d n).card:ℤ) := Nat.find_spec he
  have hu : ((up a d n).card:ℤ) = m := by
    have hstep : ∀ k, (up a d (k+1)).card ≤ (up a d k).card + 1 := by
      intro k
      have hh : up a d (k+1) ⊆ insert k (up a d k) := by
        intro j hj
        obtain ⟨hj,hp⟩ := mem_filter.mp hj
        rw [range_add_one,mem_insert] at hj
        exact mem_insert.mpr (hj.imp_right (fun h => mem_filter.mpr ⟨h,hp⟩))
      exact (card_le_card hh).trans (card_insert_le _ _)
    have hprev : ∀ k < n, ¬m ≤ ((up a d k).card:ℤ) := fun _ h => Nat.find_min he h
    generalize n = k at hmin hprev ⊢
    cases k with
    | zero => simp [up] at hmin; omega
    | succ k =>
      have := hstep k
      have := hprev k (by omega)
      omega
  refine ⟨image (fun i => D (i+1)) (up a d n),?_,?_⟩
  · rw [card_image_of_injective _ (by intro i j h; exact Nat.succ.inj (d_inj a d h))]
    exact hu
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hp : 0 < D (i+1) := (mem_filter.mp hi).2
    have := rise_bound a d ha n i hi'
    exact ⟨by omega,by omega,i,by omega,rfl⟩

end Lozio
