import OMAReductions.R_oeis_a257904_R1
/-!
Quantitative bounds for the greedy differences problem OEIS A257904.
Lozio
-/
open OMA.S_oeis_a257904 OMA.R_oeis_a257904_R1 Finset
namespace Lozio
variable (a d : ℤ)
local notation "A" => aSeq a d
local notation "D" => dSeq a d

theorem upper (k : ℕ) : A (k+1) ≤ 2*k+3 := by
  obtain ⟨m, hm, _, _, _, hmin⟩ := step_spec a d k
  let r := range (k+1)
  have hc : Icc (1 : ℤ) (m:ℤ) ⊆ image A r ∪ image (fun i => A k + D i) r := by
    intro v hv
    obtain ⟨hv1,hv2⟩ := mem_Icc.mp hv
    by_contra h
    simp only [mem_union,mem_image,r,mem_range] at h
    have := hmin (v-1).toNat (by
      intro i hi he
      exact h (Or.inr ⟨i,by omega,by omega⟩)) (by
      intro i hi he
      exact h (Or.inl ⟨i,by omega,by omega⟩))
    omega
  have hh := (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  simp only [r, card_range, Int.card_Icc] at hh
  omega

noncomputable def up (n : ℕ) := (range n).filter (fun i => 0 < D (i+1))
noncomputable def down (n : ℕ) := (range n).filter (fun i => ¬0 < D (i+1))

theorem signs (n : ℕ) : (up a d n).card + (down a d n).card = n := by
  rw [up,down,card_filter_add_card_filter_not,card_range]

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

lemma tri_map (s : Finset ℕ) (f : ℕ → ℤ) (hf : Function.Injective f)
    (h : ∀ i ∈ s, 0 < f i) :
    (s.card:ℤ)*((s.card:ℤ)+1) ≤ 2 * ∑ i ∈ s, f i := by
  have H := tri (image f s) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact h i hi)
  rwa [card_image_of_injective _ hf, sum_image hf.injOn] at H

theorem signs_bound (ha : 0 ≤ a) (n : ℕ) :
    let p : ℤ := (up a d n).card
    let q : ℤ := (down a d n).card
    q * (q+1) ≤ 2*p*(2*n+2-p) + 2*a := by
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
    have hz := (mem_filter.mp hi).2
    have ne := a_fresh a d i i le_rfl
    change ¬0 < D (i+1) at hz
    rw [d_succ] at hz ⊢
    omega)
  have hp : (∑ i ∈ U, D (i+1)) + 2*(∑ i ∈ U, ((n:ℤ)-i)) ≤ U.card*(2*(n:ℤ)+3) := by
    rw [Finset.mul_sum, ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i _
    have := upper a d i
    have := a_nonneg a d ha i
    rw [d_succ]
    omega
  have htelescope : (∑ i ∈ U, D (i+1)) + (∑ i ∈ B, D (i+1)) = A n - a := by
    unfold U B up down
    rw [sum_filter_add_sum_filter_not]
    simp_rw [d_succ]
    rw [sum_range_sub,a_zero]
  rw [sum_neg_distrib] at hn
  have := a_nonneg a d ha n
  dsimp only
  unfold U B at *
  nlinarith

/-- If m is still missing, all edges entirely above m have mutually distinct
earlier negative blockers. Each vertex below m can protect at most two edges. -/
theorem missing_up (ha : 0 ≤ a) (hd : 0 ≤ d) (n : ℕ) (m : ℤ)
    (hm : 1 ≤ m) (hmiss : ∀ i ≤ n, A i ≠ m) :
    ((up a d n).card:ℤ) ≤ 2*m-1 := by
  let L := (range n).filter (fun i => A i < m)
  let R := (range n).filter (fun i => A (i+1) < m)
  let T := (range n).filter (fun i => m < A i ∧ m < A (i+1))
  have hl := card_le_card_of_injOn (s:=L) (t:=Ico (0:ℤ) m) A (by
    intro i hi
    exact mem_Ico.mpr ⟨a_nonneg a d ha i, (mem_filter.mp hi).2⟩) (a_inj a d).injOn
  have hr := card_le_card_of_injOn (s:=R) (t:=Ico (1:ℤ) m) (fun i => A (i+1)) (by
    intro i hi
    exact mem_Ico.mpr ⟨a_pos a d i, (mem_filter.mp hi).2⟩)
    (by intro i _ j _ h; exact Nat.succ.inj (a_inj a d h))
  have hcov : range n ⊆ L ∪ R ∪ T := by
    intro i hi
    have hu := mem_range.mp hi
    have h1 := hmiss i (by omega)
    have h2 := hmiss (i+1) (by omega)
    simp only [L,R,T,mem_union,mem_filter,hi,true_and]
    omega
  have hc := (card_le_card hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (le_refl _)))
  have ht := card_le_card_of_injOn (s:=T) (t:=image (fun i => D (i+1)) (down a d n))
      (fun i => m-A i) (by
    intro i hi
    obtain ⟨hi,hx,hy⟩ := mem_filter.mp hi
    have hin := mem_range.mp hi
    obtain ⟨r,hval,_,_,_,hmin⟩ := step_spec a d i
    have hprior : ∃ j ≤ i, D j = m - A i := by
      by_contra hno
      push Not at hno
      have := hmin (m-1).toNat (by
        intro j hj he
        exact hno j hj (by omega)) (by
        intro j hj he
        exact hmiss j (by omega) (by omega))
      omega
    obtain ⟨j,hj,hj'⟩ := hprior
    cases j with
    | zero => rw [d_zero] at hj'; omega
    | succ j =>
      refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,hj'⟩
      omega)
    (by intro i _ j _ h; apply a_inj a d; dsimp at h; omega)
  have ht' : T.card ≤ (down a d n).card := ht.trans card_image_le
  rw [Int.card_Ico] at hl hr
  rw [card_range] at hc
  have := signs a d n
  omega

/-- The companion estimate, allowing for the initial value and the final height. -/
theorem reverse_bound (ha : 0 ≤ a) (n : ℕ) :
    let p : ℤ := (up a d n).card
    let q : ℤ := (down a d n).card
    p * (p+1) ≤ 2*q*(2*n-q) + 4*n + 2 := by
  let U := up a d n
  let B := down a d n
  have ht := tri_map B (fun i => (n:ℤ)-i) (by intro i j h; dsimp at h; omega) (by
    intro i hi
    have := mem_range.mp (mem_filter.mp hi).1
    omega)
  have hn := tri_map U (fun i => D (i+1)) (by
    intro i j h
    exact Nat.succ.inj (d_inj a d h)) (fun _ hi => (mem_filter.mp hi).2)
  have hl : ∑ i ∈ B, (if i = 0 then a else (0:ℤ)) ≤ a := by
    rw [sum_ite_eq']
    split <;> omega
  have hp : (∑ i ∈ B, - D (i+1)) + 2*(∑ i ∈ B, ((n:ℤ)-i)) ≤
      B.card*(2*(n:ℤ)+1) + ∑ i ∈ B, (if i = 0 then a else (0:ℤ)) := by
    rw [Finset.mul_sum, ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have := a_pos a d i
    rw [d_succ]
    cases i with
    | zero => rw [a_zero, if_pos rfl]; omega
    | succ i => have := upper a d i; rw [if_neg (by omega)]; omega
  have htelescope : (∑ i ∈ U, D (i+1)) + (∑ i ∈ B, D (i+1)) = A n - a := by
    unfold U B up down
    rw [sum_filter_add_sum_filter_not]
    simp_rw [d_succ]
    rw [sum_range_sub,a_zero]
  rw [sum_neg_distrib] at hp
  dsimp only
  cases n with
  | zero => simp [up,down]
  | succ k =>
    have := upper a d k
    unfold U B at *
    push_cast at *
    nlinarith

/-- Uniform linear growth of both sign counts, even when the initial
difference is negative. -/
theorem both_signs (ha : 0 ≤ a) (n : ℕ) :
    2*(n:ℤ) < 11*(up a d n).card + 2 + 2*a ∧ 2*n < 11*(down a d n).card + 48 := by
  have hs := signs a d n
  have he := signs_bound a d ha n
  have he' := reverse_bound a d ha n
  dsimp only at he he'
  let p : ℤ := (up a d n).card
  let q : ℤ := (down a d n).card
  have hsum : (n:ℤ) = p + q := by unfold p q; omega
  have h0 : 0 ≤ p := by unfold p; omega
  have h1 : 0 ≤ q := by unfold q; omega
  rw [hsum] at he he'
  change q*(q+1) ≤ 2*p*(2*(p+q)+2-p) + 2*a at he
  change p*(p+1) ≤ 2*q*(2*(p+q)-q) + 4*(p+q) + 2 at he'
  constructor
  · by_contra h
    have H : 9*p + 2 + 2*a ≤ 2*q := by unfold p q; omega
    nlinarith [mul_nonneg (show 0 ≤ 2*q - 9*p - 2 - 2*a by omega)
      (show 0 ≤ 2*q + p + 2 + 2*a by omega), mul_nonneg h0 ha]
  · by_contra h
    have H : 9*q + 48 ≤ 2*p := by unfold p q; omega
    nlinarith [mul_nonneg (show 0 ≤ 2*p - 9*q - 48 by omega)
      (show 0 ≤ 2*p + q + 42 by omega)]

/-- Each positive m appears within a linear bound in m and the initial value.
The bound is uniform in the nonnegative initial difference. -/
theorem hits (ha : 0 ≤ a) (hd : 0 ≤ d) (n : ℕ) (m : ℤ) (hm : 1 ≤ m)
    (hn : 11*m + a ≤ (n:ℤ)) : ∃ i ≤ n, A i = m := by
  by_contra h
  push Not at h
  have hp := missing_up a d ha hd n m hm h
  have := (both_signs a d ha n).1
  omega

/-- For each sign at least m distinct magnitudes through 11m + 2a + 39 occur,
already within the indicated prefix. In particular both sets of magnitudes
have lower asymptotic density at least 1/11. -/
theorem density (ha : 0 ≤ a) (m : ℤ) (hm : 1 ≤ m) :
    let n := ((11*m + 2*a + 38)/2).toNat
    let B := 11*m + 2*a + 39
    ∃ U V : Finset ℤ, m ≤ (U.card:ℤ) ∧ m ≤ (V.card:ℤ) ∧
      (∀ x ∈ U, 1 ≤ x ∧ x ≤ B ∧ ∃ i < n, D (i+1) = x) ∧
      (∀ x ∈ V, 1 ≤ x ∧ x ≤ B ∧ ∃ i < n, D (i+1) = -x) := by
  let n := ((11*m + 2*a + 38)/2).toNat
  have ⟨hp,hq⟩ := both_signs a d ha n
  have hsize : 11*m + 2*a + 37 ≤ 2*(n:ℤ) ∧ 2*(n:ℤ) ≤ 11*m + 2*a + 38 := by
    unfold n
    omega
  refine ⟨image (fun i => D (i+1)) (up a d n), image (fun i => - D (i+1)) (down a d n),
    ?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ (by intro i j h; exact Nat.succ.inj (d_inj a d h))]
    omega
  · rw [card_image_of_injective _ (by intro i j h; exact Nat.succ.inj (d_inj a d (neg_inj.mp h)))]
    omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have h1 := mem_range.mp (mem_filter.mp hi).1
    have h2 : 0 < D (i+1) := (mem_filter.mp hi).2
    refine ⟨by omega,?_,i,h1,rfl⟩
    rw [d_succ]
    have := upper a d i
    have := a_nonneg a d ha i
    omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have h1 := mem_range.mp (mem_filter.mp hi).1
    have h2 : ¬0 < D (i+1) := (mem_filter.mp hi).2
    have hz : D (i+1) ≠ 0 := by
      rw [d_succ]
      have := a_fresh a d i i le_rfl
      omega
    refine ⟨by omega,?_,i,h1,by simp⟩
    rw [d_succ]
    have := a_pos a d i
    cases i with
    | zero => rw [a_zero]; omega
    | succ i => have := upper a d i; omega

/-- Neither sign has arbitrarily large multiplicative gaps in its support. -/
theorem multiplicative_gaps (ha : 0 ≤ a) (m : ℤ) (hm : 1 ≤ m) :
    (∃ i : ℕ, m ≤ D (i+1) ∧ D (i+1) ≤ 11*m + 2*a + 39) ∧
    (∃ i : ℕ, m ≤ - D (i+1) ∧ - D (i+1) ≤ 11*m + 2*a + 39) := by
  obtain ⟨U,V,hu,hv,uprops,vprops⟩ := density a d ha m hm
  have aux : ∀ S : Finset ℤ, m ≤ (S.card:ℤ) → (∀ x ∈ S, 1 ≤ x) → ∃ x ∈ S, m ≤ x := by
    intro S hc hp
    by_contra h
    push Not at h
    have := card_le_card (show S ⊆ Ico (1:ℤ) m from fun i hi => mem_Ico.mpr ⟨hp _ hi,h i hi⟩)
    rw [Int.card_Ico] at this
    omega
  obtain ⟨x,hx,hxm⟩ := aux U hu (fun i hi => (uprops i hi).1)
  obtain ⟨y,hy,hym⟩ := aux V hv (fun i hi => (vprops i hi).1)
  obtain ⟨_,hxb,i,_,hi⟩ := uprops x hx
  obtain ⟨_,hyb,j,_,hj⟩ := vprops y hy
  exact ⟨⟨i,by omega,by omega⟩,⟨j,by omega,by omega⟩⟩

/-- Quantitative lower counts away from zero, separately for both signs. -/
theorem intervals (ha : 0 ≤ a) (l r : ℤ) (hl : 1 ≤ l) (hr : 1 ≤ r) :
    let m := l + r - 1
    let n := ((11*m + 2*a + 38)/2).toNat
    let B := 11*m + 2*a + 39
    ∃ U V : Finset ℤ, r ≤ (U.card:ℤ) ∧ r ≤ (V.card:ℤ) ∧
      (∀ x ∈ U, l ≤ x ∧ x ≤ B ∧ ∃ i < n, D (i+1) = x) ∧
      (∀ x ∈ V, l ≤ x ∧ x ≤ B ∧ ∃ i < n, D (i+1) = -x) := by
  obtain ⟨U,V,hu,hv,uprops,vprops⟩ := density a d ha (l+r-1) (by omega)
  have cut : ∀ S : Finset ℤ, l+r-1 ≤ (S.card:ℤ) → (∀ x ∈ S, 1 ≤ x) →
      r ≤ ((S.filter (fun x => l ≤ x)).card:ℤ) := by
    intro S hs hp
    have hc := card_le_card (show (S.filter (fun x => ¬ l ≤ x)) ⊆ Ico (1:ℤ) l from by
      intro i hi
      obtain ⟨hi,hlt⟩ := mem_filter.mp hi
      exact mem_Ico.mpr ⟨hp i hi,lt_of_not_ge hlt⟩)
    rw [Int.card_Ico] at hc
    have := card_filter_add_card_filter_not (s:=S) (fun x => l ≤ x)
    omega
  refine ⟨_,_,cut U hu (fun x hx => (uprops x hx).1),cut V hv (fun x hx => (vprops x hx).1),?_,?_⟩
  · intro x hx
    obtain ⟨hx,hxl⟩ := mem_filter.mp hx
    exact ⟨hxl,(uprops x hx).2⟩
  · intro x hx
    obtain ⟨hx,hxl⟩ := mem_filter.mp hx
    exact ⟨hxl,(vprops x hx).2⟩
end Lozio
