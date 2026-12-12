import Finite
/-!
Only the seeds that occur as blockers along a finite list of walks
need actual enumeration for a prescribed nonzero difference.
Lozio
-/
open OMA.S_oeis_a257904 OMA.R_oeis_a257904_R1
namespace Lozio

def traceAux (cap : ℕ) (t x : ℤ) (A D : List ℤ) : ℕ → List ℤ × List ℤ
  | 0 => (A,D)
  | n+1 =>
      if t ∈ D then (A,D)
      else
        let y := scan A D x 1 cap
        traceAux cap t y (y::A) ((y-x)::D) n

def traceAt (t a d : ℤ) (n : ℕ) := traceAux (2*n) t a [a] [d] n

lemma trace_aux_correct (a d t : ℤ) (i n cap : ℕ) (hc : 2*(i+n) ≤ cap) :
    ∃ k ≤ i+n, (k = i+n ∨ Hit a d t k) ∧
      traceAux cap t (aSeq a d i) ((hist a d i).map Prod.fst) ((hist a d i).map Prod.snd) n =
      ((hist a d k).map Prod.fst, (hist a d k).map Prod.snd) := by
  induction n generalizing i with
  | zero => exact ⟨i,le_rfl,Or.inl rfl,rfl⟩
  | succ n ih =>
    rw [traceAux]
    split
    · rename_i h
      exact ⟨i,by omega,Or.inr ((mem_snd a d i t).mp h),rfl⟩
    · rw [scan_step a d i cap (by omega)]
      dsimp only
      rw [← d_succ]
      obtain ⟨k,hk,hk',he⟩ := ih (i+1) (by omega)
      rw [hist_succ,List.map_cons,List.map_cons] at he
      refine ⟨k,by omega,?_,he⟩
      rcases hk' with ht | ht
      · exact Or.inl (by omega)
      · exact Or.inr ht

lemma trace_correct (t a d : ℤ) (n : ℕ) :
    ∃ k ≤ n, (k = n ∨ Hit a d t k) ∧
      traceAt t a d n = ((hist a d k).map Prod.fst, (hist a d k).map Prod.snd) := by
  have hh := trace_aux_correct a d t 0 n (2*n) (by omega)
  rw [a_zero,hist] at hh
  simpa only [traceAt,List.map_cons,List.map_nil,Nat.zero_add] using hh

lemma trace_hit {t a d : ℤ} {n : ℕ} (ht : t ∈ (traceAt t a d n).2) :
    ∃ k ≤ n, Hit a d t k ∧
      traceAt t a d n = ((hist a d k).map Prod.fst, (hist a d k).map Prod.snd) := by
  obtain ⟨k,hk,_,he⟩ := trace_correct t a d n
  rw [he] at ht
  exact ⟨k,hk,(mem_snd a d k t).mp ht,he⟩

lemma trace_complete {t a d : ℤ} {n : ℕ} (h : Hit a d t n) : t ∈ (traceAt t a d n).2 := by
  obtain ⟨k,hk,ht,he⟩ := trace_correct t a d n
  rw [he]
  apply (mem_snd a d k t).mpr
  rcases ht with rfl | hh
  · exact h
  · exact hh

def maskA (p : List ℤ × List ℤ) : List ℤ :=
  0 :: 1 :: (p.1 ++ p.2.map (fun v => 1-v))

lemma not_mem_A {a b d : ℤ} {k : ℕ} (ha : 0 ≤ a)
    (h : a ∉ maskA ((hist b d k).map Prod.fst, (hist b d k).map Prod.snd)) :
    1 < a ∧ (∀ j ≤ k, aSeq b d j ≠ a) ∧ (∀ j ≤ k, dSeq b d j ≠ 1-a) := by
  simp only [maskA,List.mem_cons,List.mem_append,List.mem_map] at h
  refine ⟨?_,?_,?_⟩
  · by_contra hn
    exact h (by omega)
  · intro j hj he
    have hh := (mem_fst b d k a).mpr ⟨j,hj,he⟩
    exact h (Or.inr (Or.inr (Or.inl (by simpa only [List.mem_map] using hh))))
  · intro j hj he
    have hh := (mem_snd b d k (1-a)).mpr ⟨j,hj,he⟩
    exact h (Or.inr (Or.inr (Or.inr ⟨1-a,by simpa only [List.mem_map] using hh,by omega⟩)))

lemma not_mem_D {a d b : ℤ} {k : ℕ} (h : d ∉ (hist a b k).map Prod.snd) :
    ∀ j ≤ k, dSeq a b j ≠ d := by
  intro j hj he
  exact h ((mem_snd a b k d).mpr ⟨j,hj,he⟩)

theorem off_axes {a d t : ℤ} {n : ℕ} (ha : 0 ≤ a) (hd : 0 ≤ d) (ht : t ≠ 0)
    (hbase : t ∈ (traceAt t 1 0 n).2)
    (hA : a ∉ maskA (traceAt t 1 0 n))
    (hD : d ∉ (traceAt t 1 0 n).2) : Hit a d t (n+1) := by
  obtain ⟨k,hk,hh,he⟩ := trace_hit hbase
  rw [he] at hA hD
  obtain ⟨ha',hu,hv⟩ := not_mem_A ha hA
  have hd' := not_mem_D hD
  have hev := shadow_d 1 d k hd'
  have hg := transfer_d ht hh hd'
  apply Hit.mono _ (Nat.succ_le_succ hk)
  apply transfer_a hd ha' hg
  · intro j hj
    rw [hev _ hj]
    exact hu _ hj
  · intro j hj
    cases j with
    | zero => rw [d_zero]; omega
    | succ j =>
      rw [d_succ, hev _ hj, hev j (by omega),← d_succ]
      exact hv _ hj

def nonnegativeTest (s : List ℤ) (f : ℤ → Bool) : Bool :=
  s.all fun x => if 0 ≤ x then f x else true

lemma nonnegative_spec (s : List ℤ) (f : ℤ → Bool) :
    nonnegativeTest s f = true ↔ ∀ x ∈ s, 0 ≤ x → f x = true := by
  simp only [nonnegativeTest,List.all_eq_true]
  constructor
  · intro h x hx hp
    simpa [hp] using h x hx
  · intro h x hx
    split
    · exact h x hx (by assumption)
    · rfl

def checkRow (t a : ℤ) (n : ℕ) : Bool :=
  let p := traceAt t a 0 (n+1)
  decide (t ∈ p.2) && nonnegativeTest p.2 (fun d => checkPair t a d (n+1))

def checkColumn (t d : ℤ) (n : ℕ) : Bool :=
  let p := traceAt t 1 d n
  decide (t ∈ p.2) && nonnegativeTest (maskA p) (fun a => checkPair t a d (n+1))

def sparse (t : ℤ) (n : ℕ) : Bool :=
  let b := traceAt t 1 0 n
  decide (t ∈ b.2) &&
    nonnegativeTest (maskA b) (fun a => checkRow t a n) &&
    nonnegativeTest b.2 (fun d => checkColumn t d n)

theorem sparse_sound {t : ℤ} {n : ℕ} (ht : t ≠ 0) (h : sparse t n = true) :
    ∀ a d, 0 ≤ a → 0 ≤ d → Hit a d t (n+1) := by
  simp only [sparse,checkRow,checkColumn,Bool.and_eq_true,decide_eq_true_eq,
    nonnegative_spec,pair_correct] at h
  obtain ⟨⟨hbase,hrow⟩,hcol⟩ := h
  intro a d ha hd
  by_cases hA : a ∈ maskA (traceAt t 1 0 n)
  · obtain ⟨h1,h2⟩ := hrow a hA ha
    by_cases hD : d ∈ (traceAt t a 0 (n+1)).2
    · exact h2 d hD hd
    · obtain ⟨k,hk,hh,he⟩ := trace_hit h1
      rw [he] at hD
      exact (transfer_d ht hh (not_mem_D hD)).mono hk
  · by_cases hD : d ∈ (traceAt t 1 0 n).2
    · obtain ⟨h1,h2⟩ := hcol d hD hd
      by_cases hA' : a ∈ maskA (traceAt t 1 d n)
      · exact h2 a hA' ha
      · obtain ⟨k,hk,hh,he⟩ := trace_hit h1
        rw [he] at hA'
        obtain ⟨ha',hu,hv⟩ := not_mem_A ha hA'
        exact (transfer_a hd ha' hh hu hv).mono (by omega)
    · exact off_axes ha hd ht hbase hA hD

/-- Starting sufficiently far away costs one step. The first step cannot
hit the given target if the starting point also exceeds 1-t. -/
theorem one_less {t : ℤ} {n : ℕ}
    (h : ∀ a d, 0 ≤ a → 0 ≤ d → Hit a d t (n+1)) (d : ℤ) (hd : 0 ≤ d) :
    Hit 1 d t n := by
  let a : ℤ := 2*n + 3 + |t|
  have ha : 2*(n:ℤ)+1 < a ∧ 1-t < a := by
    unfold a
    have := neg_le_abs t
    have := abs_nonneg t
    omega
  have he : ∀ i ≤ n, aSeq a d (i+1) = aSeq 1 d i := by
    apply shadow_a a d hd n (by omega)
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
  obtain ⟨i,hi,ht⟩ := h a d (by omega) hd
  cases i with
  | zero =>
    rw [d_zero] at ht
    exact ⟨0,by omega,by rw [d_zero,ht]⟩
  | succ i =>
    cases i with
    | zero =>
      rw [d_succ,first_one a d (by omega) hd,a_zero] at ht
      omega
    | succ i =>
      rw [d_succ,he (i+1) (by omega),he i (by omega),← d_succ] at ht
      exact ⟨i+1,by omega,ht⟩

theorem sparse_complete {t : ℤ} {n : ℕ} (h : ∀ a d, 0 ≤ a → 0 ≤ d → Hit a d t (n+1)) :
    sparse t n = true := by
  simp only [sparse,checkRow,checkColumn,Bool.and_eq_true,decide_eq_true_eq,
    nonnegative_spec,pair_correct]
  refine ⟨⟨trace_complete (one_less h 0 le_rfl),?_⟩,?_⟩
  · intro a _ ha
    exact ⟨trace_complete (h a 0 ha le_rfl),fun d _ hd => (h a d ha hd).mono (by omega)⟩
  · intro d _ hd
    exact ⟨trace_complete (one_less h d hd),fun a _ ha => h a d ha hd⟩

/-- At each positive horizon the sparse test is necessary and sufficient. -/
theorem sparse_at (t : ℤ) (ht : t ≠ 0) (n : ℕ) :
    sparse t n = true ↔ ∀ a d, 0 ≤ a → 0 ≤ d → Hit a d t (n+1) :=
  ⟨sparse_sound ht, sparse_complete⟩

theorem sparse_iff (t : ℤ) (ht : t ≠ 0) :
    (∀ a d, 0 ≤ a → 0 ≤ d → ∃ i, dSeq a d i = t) ↔ ∃ n : ℕ, sparse t n = true := by
  constructor
  · intro h
    obtain ⟨n,hc⟩ := (uniform_iff t ht).mp h
    exact ⟨n,sparse_complete (certify ht hc)⟩
  · rintro ⟨n,hc⟩ a d ha hd
    obtain ⟨i,_,hi⟩ := sparse_sound ht hc a d ha hd
    exact ⟨i,hi⟩

end Lozio
