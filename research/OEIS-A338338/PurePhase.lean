import Greedy

/-!
OEIS A338338. Local consequences of an omitted integer.
Lozio

Source https://oeis.org/A338338
The local module Greedy is the unchanged R1.H1 proof by josephabickel.
The support test develops desk note 2394556 on A338451 and the greedy
rule of notes 498255 and 498482 on A338338.
-/

open OMA.S_oeis_a338338
namespace Lozio.A338338

variable {a : ℕ → ℕ} {n p k : ℕ}

def Missing (a : ℕ → ℕ) (k n : ℕ) : Prop :=
  0 < k ∧ ∀ i, 1 ≤ i → i ≤ n → a i ≠ k

lemma Missing.restrict {m : ℕ} (h : Missing a k n) (hm : m ≤ n) : Missing a k m :=
  ⟨h.1,fun i hi hi' => h.2 i hi (hi'.trans hm)⟩

lemma stop_iff (h : Valid a) (hn : 1 ≤ n) (hp : Nat.Prime p) (hd : p ∣ a n) :
    (¬ p ∣ a (n+1)) ↔ 3 ≤ n ∧ p ∣ a (n-1) ∧ p ∣ a (n-2) := by
  obtain ⟨j,hj,hjn,hnj,h0,h1,h2,hb,he⟩ := h.2.2 p hp n hn hd
  constructor
  · intro hs
    have eq : n = j+2 := by
      by_contra hne
      rcases (show n = j ∨ n = j+1 by omega) with hh | hh
      · exact hs (by rw [hh]; exact h1)
      · exact hs (by rw [hh]; exact h2)
    exact ⟨by omega,by rwa [show n-1 = j+1 by omega],by rwa [show n-2 = j by omega]⟩
  · rintro ⟨hl,ha,hc⟩
    have eq : n = j+2 := by
      by_contra hne
      rcases hb with hh | hh
      · omega
      apply hh
      rcases (show j-1 = n-1 ∨ j-1 = n-2 by omega) with hh' | hh'
      · rwa [hh']
      · rwa [hh']
    rwa [show n+1 = j+3 by omega]

/-- At every large successor some divisor of its predecessor distinguishes
that successor from the omitted integer. -/
theorem mismatch (h : LexLeast a) (hk : Missing a k n) (hn : 1 ≤ n)
    (hy : k < a (n+1)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ a n ∧ ¬ (q ∣ k ↔ q ∣ a (n+1)) := by
  by_contra! hno
  apply hy.not_ge
  refine OMA.solution a h (n+1) (by omega) k hk.1
    (fun i hi hi1 => hk.2 i hi (by omega)) ?_ ?_
  · intro q hq _ hd hs
    rw [show n+1-1 = n by omega] at hd
    apply (hno q hq hd).mpr
    by_contra hstop
    obtain ⟨hb,h1,h2⟩ := (stop_iff h.1 hn hq hd).mp hstop
    exact hs ⟨by omega,by rwa [show n+1-2 = n-1 by omega],
      by rwa [show n+1-3 = n-2 by omega]⟩
  · intro q hq hb hd h1 h2 hqk
    rw [show n+1-1 = n by omega] at hd
    have hstop := (stop_iff h.1 hn hq hd).mpr ⟨by omega,
      by rwa [show n-1 = n+1-2 by omega],by rwa [show n-2 = n+1-3 by omega]⟩
    exact hstop ((hno q hq hd).mp hqk)

/-- A single power followed by a large value decides divisibility of
every smaller omitted integer by that prime. -/
theorem phase (h : LexLeast a) (hk : Missing a k n) (hn : 1 ≤ n)
    (hp : Nat.Prime p) {e : ℕ} (he : a n = p^e) (hy : k < a (n+1)) :
    p ∣ k ↔ ¬ p ∣ a (n+1) := by
  obtain ⟨q,hq,hd,hne⟩ := mismatch h hk hn hy
  rw [he] at hd
  have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
  subst q
  tauto

/-- If p divides k, a large power must be third. A different prime of k
must finish its own triple exactly one index earlier. -/
theorem predecessor (h : LexLeast a) (hk : Missing a k n) (hn : 1 ≤ n)
    (hp : Nat.Prime p) (hpk : p ∣ k) {e : ℕ} (he : a n = p^e)
    (hx : k < a n) (hy : k < a (n+1)) :
    (¬p ∣ a (n+1)) ∧ p ∣ a (n-1) ∧ p ∣ a (n-2) ∧ 4 ≤ n ∧
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ k ∧ q ∣ a (n-3) ∧ q ∣ a (n-2) ∧
      q ∣ a (n-1) ∧ ¬q ∣ a n := by
  have hstop := (phase h hk hn hp he hy).mp hpk
  have hd : p ∣ a n := by
    have : e ≠ 0 := by
      intro hzero
      rw [hzero,pow_zero] at he
      have := hk.1
      omega
    rw [he]
    exact dvd_pow_self p this
  obtain ⟨h3,h1,h2⟩ := (stop_iff h.1 hn hp hd).mp hstop
  have hprev := mismatch h (hk.restrict (Nat.sub_le n 1)) (show 1 ≤ n-1 by omega)
    (by rwa [show n-1+1 = n by omega])
  rw [show n-1+1 = n by omega] at hprev
  obtain ⟨q,hq,hq1,hm⟩ := hprev
  have hne : q ≠ p := by
    intro eq
    subst q
    exact hm (iff_of_true hpk hd)
  have hq0 : ¬q ∣ a n := by
    rw [he]
    exact fun hh => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hh))
  have hqk : q ∣ k := by tauto
  obtain ⟨hl,hq2,hq3⟩ := (stop_iff h.1 (by omega : 1 ≤ n-1) hq hq1).mp
    (by rwa [show n-1+1 = n by omega])
  exact ⟨hstop,h1,h2,by omega,q,hq,hne,hqk,
    by rwa [show n-3 = n-1-2 by omega],by rwa [show n-2 = n-1-1 by omega],hq1,hq0⟩

/-- For an omitted integer with exactly two prime factors, every such
preceding triple for q is shared with a prime outside the pair. -/
theorem synchronized (h : LexLeast a) (hk : Missing a k n) (hn : 1 ≤ n)
    (hp : Nat.Prime p) (hpk : p ∣ k) {q : ℕ}
    (hs : ∀ t : ℕ, t.Prime → t ∣ k → t = p ∨ t = q)
    {e : ℕ} (he : a n = p^e)
    (hw : k < a (n-1)) (hx : k < a n) (hy : k < a (n+1)) :
    4 ≤ n ∧ q.Prime ∧ q ≠ p ∧ q ∣ k ∧
    ∃ r : ℕ, r.Prime ∧ ¬ r ∣ k ∧
      ∀ t ∈ ({q,r} : Set ℕ), t ∣ a (n-3) ∧ t ∣ a (n-2) ∧ t ∣ a (n-1) ∧ ¬ t ∣ a n := by
  obtain ⟨_,hp1,hp2,h4,s,hsp,hsn,hsk,hs3,hs2,hs1,hs0⟩ :=
    predecessor h hk hn hp hpk he hx hy
  have heq : s = q := (hs s hsp hsk).resolve_left hsn
  subst s
  have hm := mismatch h (hk.restrict (Nat.sub_le n 2)) (show 1 ≤ n-2 by omega) (by rwa [show n-2+1 = n-1 by omega])
  rw [show n-2+1 = n-1 by omega] at hm
  obtain ⟨r,hr,hr2,hne⟩ := hm
  have hrk : ¬r ∣ k := by
    intro hd
    apply hne
    refine iff_of_true hd ?_
    rcases hs r hr hd with hh | hh
    · rwa [hh]
    · rwa [hh]
  have hr1 : r ∣ a (n-1) := by tauto
  have hr0 : ¬r ∣ a n := by
    intro hd
    rw [he] at hd
    have hh := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)
    exact hrk (by rwa [hh])
  obtain ⟨_,_,hr3⟩ := (stop_iff h.1 (by omega : 1 ≤ n-1) hr hr1).mp
    (by rwa [show n-1+1 = n by omega])
  refine ⟨h4,hsp,hsn,hsk,r,hr,hrk,?_⟩
  intro t ht
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl
  · exact ⟨hs3,hs2,hs1,hs0⟩
  · exact ⟨by rwa [show n-3 = n-1-2 by omega],hr2,hr1,hr0⟩

/-- Two occurrences with opposite successor divisibility certify coverage
of an entire initial interval, with a bound on the hitting indices. -/
theorem two_phases (h : LexLeast a) {m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hp : Nat.Prime p) {e f : ℕ} (he : a n = p^e) (hf : a m = p^f)
    (hyes : p ∣ a (n+1)) (hno : ¬p ∣ a (m+1))
    (hk : 0 < k) (hx : k < a (n+1)) (hy : k < a (m+1)) :
    ∃ i, 1 ≤ i ∧ i ≤ max n m ∧ a i = k := by
  by_contra! hmiss
  have hmss : Missing a k (max n m) := ⟨hk,hmiss⟩
  have ha := phase h (hmss.restrict (le_max_left n m)) hn hp he hx
  have hb := phase h (hmss.restrict (le_max_right n m)) hm hp hf hy
  exact ha.mp (hb.mpr hno) hyes

/-- A power with a predecessor supported on at most one other prime
forces all smaller two-prime candidates involving p to have occurred. -/
theorem two_prime_prefix (h : LexLeast a) (hn : 1 ≤ n)
    (hp : Nat.Prime p) {e : ℕ} (he : a n = p^e)
    (hw : k < a (n-1)) (hx : k < a n) (hy : k < a (n+1))
    (thin : ∀ s t : ℕ, s.Prime → t.Prime → s ≠ p → t ≠ p →
      s ∣ a (n-1) → t ∣ a (n-1) → s = t)
    (hk : 0 < k) (hpk : p ∣ k) {q : ℕ}
    (hs : ∀ t : ℕ, t.Prime → t ∣ k → t = p ∨ t = q) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = k := by
  by_contra! hmiss
  obtain ⟨_,hq,hne,hqk,r,hr,hrk,hblock⟩ :=
    synchronized h ⟨hk,hmiss⟩ hn hp hpk hs he hw hx hy
  have hrp : r ≠ p := fun e => hrk (by rwa [e])
  have eq := thin r q hr hq hrp hne
    (hblock r (by simp)).2.2.1 (hblock q (by simp)).2.2.1
  exact hrk (by rwa [eq])

/-- An unbounded supply of opposite-phase pairs suffices for surjectivity.
The prime may vary from pair to pair. -/
theorem criterion (h : LexLeast a)
    (pairs : ∀ B : ℕ, ∃ n m p e f : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ p.Prime ∧
      a n = p^e ∧ a m = p^f ∧ p ∣ a (n+1) ∧ ¬p ∣ a (m+1) ∧
      B < a (n+1) ∧ B < a (m+1)) :
    Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  refine ⟨fun i hi => h.1.1 i hi,h.1.2.1,?_⟩
  intro t ht
  obtain ⟨n,m,p,e,f,hn,hm,hp,he,hf,hy,hn',hx,hx'⟩ := pairs t
  obtain ⟨i,hi,_,hit⟩ := two_phases h hn hm hp he hf hy hn' (show 0 < t from ht) hx hx'
  exact ⟨i,hi,hit⟩

/-- A terminal power forces an entire initial interval if its predecessor
has no small prime divisor other than p. -/
theorem end_prefix (h : LexLeast a) (hn : 1 ≤ n)
    (hp : Nat.Prime p) {e : ℕ} (he : a n = p^e)
    (hs : ¬p ∣ a (n+1)) (hk : 0 < k) (hx : k < a n) (hy : k < a (n+1))
    (large : ∀ q : ℕ, q.Prime → q ≠ p → q ∣ a (n-1) → k < q) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = k := by
  by_contra! hmiss
  have hm : Missing a k n := ⟨hk,hmiss⟩
  have hpk := (phase h hm hn hp he hy).mpr hs
  obtain ⟨_,_,_,_,q,hq,hne,hqk,_,_,hd,_⟩ := predecessor h hm hn hp hpk he hx hy
  exact (large q hq hne hd).not_ge (Nat.le_of_dvd hk hqk)

/-- A sufficient condition needing only powers that end their runs. -/
theorem end_criterion (h : LexLeast a)
    (ends : ∀ B : ℕ, ∃ n p e : ℕ, 1 ≤ n ∧ p.Prime ∧ a n = p^e ∧
      ¬p ∣ a (n+1) ∧ B < a n ∧ B < a (n+1) ∧
      ∀ q : ℕ, q.Prime → q ≠ p → q ∣ a (n-1) → B < q) :
    Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  refine ⟨fun i hi => h.1.1 i hi,h.1.2.1,?_⟩
  intro t ht
  obtain ⟨n,p,e,hn,hp,he,hs,hx,hy,hl⟩ := ends t
  obtain ⟨i,hi,_,hit⟩ := end_prefix h hn hp he hs (show 0 < t from ht) hx hy hl
  exact ⟨i,hi,hit⟩

end Lozio.A338338
