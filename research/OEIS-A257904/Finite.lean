import Uniform
/-!
A finite, executable decision test at a fixed horizon for OEIS A257904.
Lozio
-/
open OMA.S_oeis_a257904 OMA.R_oeis_a257904_R1 Finset
namespace Lozio

def scan (A D : List ℤ) (x v : ℤ) : ℕ → ℤ
  | 0 => v
  | c+1 => if v ∈ A ∨ v-x ∈ D then scan A D x (v+1) c else v

lemma scan_correct (A D : List ℤ) (x y v : ℤ) (c : ℕ)
    (low : v ≤ y) (high : y ≤ v+c)
    (hy : y ∉ A) (hd : y-x ∉ D)
    (hsmall : ∀ w, v ≤ w → w < y → w ∈ A ∨ w-x ∈ D) :
    scan A D x v c = y := by
  induction c generalizing v with
  | zero => rw [scan]; omega
  | succ c ih =>
    rw [scan]
    split
    · rename_i h
      have hv : v ≠ y := by
        intro he
        subst v
        exact h.elim hy hd
      exact ih (v+1) (by omega) (by omega) (fun w hw hw' => hsmall w (by omega) hw')
    · rename_i h
      exact le_antisymm low (le_of_not_gt (fun hlt => h (hsmall v le_rfl hlt)))

lemma scan_step (a d : ℤ) (i cap : ℕ) (hc : 2*i+2 ≤ cap) :
    scan ((hist a d i).map Prod.fst) ((hist a d i).map Prod.snd) (aSeq a d i) 1 cap =
      aSeq a d (i+1) := by
  apply scan_correct
  · exact a_pos _ _ _
  · have := upper a d i
    omega
  · rw [mem_fst]
    rintro ⟨j,hj,h⟩
    exact a_fresh _ _ _ _ hj h
  · rw [← d_succ,mem_snd]
    rintro ⟨j,hj,h⟩
    exact d_fresh _ _ _ _ hj h
  · intro w hw hlt
    rw [mem_fst,mem_snd]
    by_contra h
    apply hlt.not_ge
    apply take_le _ _ _ _ hw
    · intro j hj he
      exact h (Or.inl ⟨j,hj,he⟩)
    · intro j hj he
      exact h (Or.inr ⟨j,hj,he⟩)

def search (cap : ℕ) (t x : ℤ) (A D : List ℤ) : ℕ → Bool
  | 0 => false
  | n+1 =>
      let y := scan A D x 1 cap
      let z := y-x
      if z = t then true else search cap t y (y::A) (z::D) n

lemma search_correct (a d t : ℤ) (i n cap : ℕ) (hc : 2*(i+n) ≤ cap) :
    search cap t (aSeq a d i) ((hist a d i).map Prod.fst) ((hist a d i).map Prod.snd) n = true ↔
      ∃ j, i < j ∧ j ≤ i+n ∧ dSeq a d j = t := by
  induction n generalizing i with
  | zero =>
    simp only [search, Nat.add_zero, Bool.false_eq_true, false_iff]
    rintro ⟨j,hj,hj',_⟩
    omega
  | succ n ih =>
    rw [search, scan_step a d i cap (by omega)]
    rw [← d_succ]
    have hi := ih (i+1) (by omega)
    rw [hist_succ, List.map_cons,List.map_cons] at hi
    dsimp only at hi
    split
    · rename_i h
      exact iff_of_true rfl ⟨i+1,by omega,by omega,h⟩
    · rename_i h
      rw [hi]
      constructor
      · rintro ⟨j,hj,hj',he⟩
        exact ⟨j,by omega,by omega,he⟩
      · rintro ⟨j,hj,hj',he⟩
        have hne : j ≠ i+1 := by intro hl; subst j; contradiction
        exact ⟨j,by omega,by omega,he⟩

def checkPair (t a d : ℤ) (n : ℕ) : Bool :=
  if d = t then true else search (2*n) t a [a] [d] n

theorem pair_correct (t a d : ℤ) (n : ℕ) :
    checkPair t a d n = true ↔ Hit a d t n := by
  rw [checkPair]
  split
  · rename_i h
    exact iff_of_true rfl ⟨0,by omega,by rw [d_zero,h]⟩
  · rename_i h
    have hh := search_correct a d t 0 n (2*n) (by omega)
    rw [a_zero, hist] at hh
    simp only [List.map_cons,List.map_nil,Nat.zero_add] at hh
    rw [hh]
    constructor
    · rintro ⟨j,_,hj,he⟩
      exact ⟨j,hj,he⟩
    · rintro ⟨j,hj,he⟩
      have hne : j ≠ 0 := by intro hl; subst j; rw [d_zero] at he; contradiction
      exact ⟨j,by omega,hj,he⟩

def checkAll (t : ℤ) (n : ℕ) : Bool :=
  (List.range (2*n+2)).all fun a =>
    (List.range (2*n+2)).all fun d => checkPair t a d n

theorem all_correct (t : ℤ) (n : ℕ) :
    checkAll t n = true ↔ Rectangle t (2*(n:ℤ)+1) n := by
  simp only [checkAll,List.all_eq_true,List.mem_range,pair_correct]
  constructor
  · intro h a d ha hab hd hdb
    simpa [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hd] using
      h a.toNat (by omega) d.toNat (by omega)
  · intro h a ha d hd
    exact h a d (by omega) (by omega) (by omega) (by omega)

theorem finite_test (t : ℤ) (ht : t ≠ 0) :
    (∀ a d, 0 ≤ a → 0 ≤ d → ∃ i, dSeq a d i = t) ↔ ∃ n : ℕ, checkAll t n = true := by
  simp_rw [all_correct]
  exact uniform_iff t ht

end Lozio
