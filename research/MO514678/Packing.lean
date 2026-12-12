import Mathlib

/-!
Lozio. A partial packing for MathOverflow 514678.
Low rows from Left to Solve note 1462276. Joining and reflecting an upper
path builds on notes 2401998 and 2448333. The new upper rows use the
unused odd multiples of three, and enter through the single vertex 10.
-/
namespace Lozio

def good (x y z : ℤ) := IsSquare (y^2 - 4*x*z)

lemma reverse {x y z : ℤ} (h : good x y z) : good z y x := by
  unfold good at *
  convert h using 1
  ring

lemma flip {x y z : ℤ} (h : good x y z) : good (-z) (-y) (-x) := by
  unfold good at *
  convert h using 1
  ring

def bottom (j s : ℤ) :=
  if s=0 then 2-3*j else if s=1 then -6*j else if s=2 then -3*j-2
  else if s=3 then 3*j-2 else if s=4 then 6*j else 3*j+2

def top (j s : ℤ) :=
  if s=0 then 30*j+57 else if s=1 then 66*j+77 else if s=2 then -96*j-134
  else if s=3 then 30*j+45 else if s=4 then 66*j+89 else -96*j-176

def lo (i : ℤ) := bottom (i/6) (i%6)
def hi (i : ℤ) := top (i/6) (i%6)

theorem row_step (f : ℤ → ℤ → ℤ)
    (h : ∀ j s : ℤ, 0 ≤ s → s < 6 →
      good (f j s) (f (j+(s+1)/6) ((s+1)%6)) (f (j+(s+2)/6) ((s+2)%6))) (k : ℤ) :
    good (f (k/6) (k%6)) (f ((k+1)/6) ((k+1)%6)) (f ((k+2)/6) ((k+2)%6)) := by
  rw [show (k+1)/6=k/6+(k%6+1)/6 by omega, show (k+2)/6=k/6+(k%6+2)/6 by omega,
      show (k+1)%6=(k%6+1)%6 by omega, show (k+2)%6=(k%6+2)%6 by omega]
  exact h _ _ (by omega) (by omega)

lemma lo_step (k : ℤ) : good (lo k) (lo (k+1)) (lo (k+2)) := by
  apply row_step bottom _ k
  intro j s hs ht
  interval_cases s <;> norm_num [bottom,good]
  · use 4; ring
  · use 9*j-2; ring
  · use 9*j+2; ring
  · use 4; ring
  · use 9*j+2; ring
  · use 9*j+7; ring

lemma hi_step (k : ℤ) : good (hi k) (hi (k+1)) (hi (k+2)) := by
  apply row_step top _ k
  intro j s hs ht
  interval_cases s <;> norm_num [top,good]
  · use 126*j+191; ring
  · use 36*j+64; ring
  · use 162*j+223; ring
  · use 126*j+199; ring
  · use 36*j+2; ring
  · use 162*j+329; ring

lemma lo_sep {k l : ℤ} (hk : 30 ≤ k) (hl : 30 ≤ l) (h : lo k = lo l) : k=l := by
  unfold lo bottom at h
  split_ifs at h <;> omega

lemma hi_sep {k l : ℤ} (hk : 6 ≤ k) (hl : 6 ≤ l)
    (h : hi k = hi l ∨ hi k = -hi l) : k=l ∧ hi k ≠ -hi l := by
  unfold hi top at *
  split_ifs at * <;> omega

lemma apart {k l j : ℤ} (_hj : 1 ≤ j) (hk : 30 ≤ k) (ht : k < 132*j+150)
    (hl : 6*j ≤ l) : lo k ≠ hi l ∧ lo k ≠ -hi l := by
  unfold lo hi bottom top
  split_ifs <;> omega

lemma lo_range {k j : ℤ} (hk : 30 ≤ k) (ht : k < 132*j+150) :
    -(132*j+144) ≤ lo k ∧ lo k ≤ 132*j+144 ∧ lo k ≠ 0 ∧ lo k ≠ 10 := by
  unfold lo bottom
  split_ifs <;> omega

lemma hi_range {k j : ℤ} (_hj : 1 ≤ j) (hk : 6*j ≤ k) (ht : k < 6*j+6*(3*j/8)) :
    -(132*j+144) ≤ hi k ∧ hi k ≤ 132*j+144 ∧ hi k ≠ 0 ∧ hi k ≠ 10 ∧ hi k ≠ -10 := by
  unfold hi top
  split_ifs <;> omega

def path (j L i : ℤ) : ℤ :=
  if i < 0 then lo (29-i)
  else if i = 0 then 10
  else if i ≤ 6*L then hi (6*j+i-1)
  else if i = 6*L+1 then 0
  else -hi (6*j+12*L+1-i)

theorem path_inj (j L : ℤ) (hj : 1 ≤ j) (hL : L=3*j/8) :
    Set.InjOn (path j L) (Set.Icc (24-(132*j+144)) (12*L+1)) := by
  intro i hi' k hk' h
  obtain ⟨il,ir⟩ := hi'
  obtain ⟨kl,kr⟩ := hk'
  have low (i : ℤ) (a : 24-(132*j+144) ≤ i) (b : i < 0) :=
    lo_range (k:=29-i) (j:=j) (by omega) (by omega)
  have high (i : ℤ) (a : 6*j ≤ i) (b : i < 6*j+6*L) :=
    hi_range (k:=i) hj a (by omega)
  have distinct (i k : ℤ) (a : 24-(132*j+144) ≤ i) (b : i < 0) (c : 6*j ≤ k) :=
    apart (k:=29-i) hj (by omega) (by omega) c
  unfold path at h
  split_ifs at h
  · have := lo_sep (by omega) (by omega) h; omega
  · have := low i il (by omega); omega
  · have := distinct i (6*j+k-1) il (by omega) (by omega); omega
  · have := low i il (by omega); omega
  · have := distinct i (6*j+12*L+1-k) il (by omega) (by omega); omega
  · have := low k kl (by omega); omega
  · omega
  · have := high (6*j+k-1) (by omega) (by omega); omega
  · omega
  · have := high (6*j+12*L+1-k) (by omega) (by omega); omega
  · have := distinct k (6*j+i-1) kl (by omega) (by omega); omega
  · have := high (6*j+i-1) (by omega) (by omega); omega
  · have := hi_sep (k:=6*j+i-1) (l:=6*j+k-1) (by omega) (by omega) (Or.inl h); omega
  · have := high (6*j+i-1) (by omega) (by omega); omega
  · have := hi_sep (k:=6*j+i-1) (l:=6*j+12*L+1-k) (by omega) (by omega) (Or.inr h); omega
  · have := low k kl (by omega); omega
  · omega
  · have := high (6*j+k-1) (by omega) (by omega); omega
  · omega
  · have := high (6*j+12*L+1-k) (by omega) (by omega); omega
  · have := distinct k (6*j+12*L+1-i) kl (by omega) (by omega); omega
  · have := high (6*j+12*L+1-i) (by omega) (by omega); omega
  · have := hi_sep (k:=6*j+k-1) (l:=6*j+12*L+1-i) (by omega) (by omega) (Or.inr h.symm); omega
  · have := high (6*j+12*L+1-i) (by omega) (by omega); omega
  · have := hi_sep (k:=6*j+12*L+1-i) (l:=6*j+12*L+1-k)
      (by omega) (by omega) (Or.inl (neg_inj.mp h))
    omega

theorem path_range (j L : ℤ) (hj : 1 ≤ j) (hL : L=3*j/8) :
    Set.MapsTo (path j L) (Set.Icc (24-(132*j+144)) (12*L+1))
      (Set.Icc (-(132*j+144)) (132*j+144)) := by
  rintro i ⟨il,ir⟩
  simp only [Set.mem_Icc, path]
  split_ifs
  · have := lo_range (k:=29-i) (j:=j) (by omega) (by omega); omega
  · omega
  · have := hi_range (k:=6*j+i-1) hj (by omega) (by omega); omega
  · omega
  · have := hi_range (k:=6*j+12*L+1-i) hj (by omega) (by omega); omega

def level (r : ℤ) := 390*r^2 + 68*r + 1

lemma step (r j L i : ℤ) (hj : j=level r) (hL : 1 ≤ L) :
    good (path j L i) (path j L (i+1)) (path j L (i+2)) := by
  have neg (k : ℤ) (h : k < 0) : path j L k = lo (29-k) := if_pos h
  have mid (k : ℤ) (h : 0 < k) (t : k ≤ 6*L) :
      path j L k = hi (6*j+k-1) := by
    simp [path, not_lt.mpr h.le, h.ne', t]
  have rev (k : ℤ) (h : 6*L+1 < k) :
      path j L k = -hi (6*j+12*L+1-k) := by
    simp [path,show ¬ k < 0 by omega,show k ≠ 0 by omega,show ¬ k ≤ 6*L by omega,h.ne']
  have zero : path j L (6*L+1) = 0 := by
    simp [path, show ¬ 6*L+1 < 0 by omega,show 6*L+1 ≠ 0 by omega]
  have ten : path j L 0 = 10 := by simp [path]
  have first : path j L 1 = 30*j+57 := by
    rw [mid 1 (by decide) (by omega),show 6*j+1-1=6*j by omega]
    simp [hi,top,show 6*j/6=j by omega,show 6*j%6=0 by omega]
  have second : path j L 2 = 66*j+77 := by
    rw [mid 2 (by decide) (by omega)]
    simp [hi,top,show (6*j+2-1)/6=j by omega,show (6*j+2-1)%6=1 by omega]
  by_cases a : i < -2
  · rw [neg _ (by omega),neg _ (by omega),neg _ (by omega)]
    convert reverse (lo_step (29-(i+2))) using 2 <;> omega
  by_cases b : i ≤ 0
  · have hl : path j L (-1) = -13 := by rw [neg _ (by decide)]; decide
    have hl' : path j L (-2) = -30 := by rw [neg _ (by decide)]; decide
    have lb : -2 ≤ i := by omega
    interval_cases i <;> norm_num only [Int.reduceNeg,Int.reduceAdd,hl,hl',ten,first,second,good]
    · rw [hj,level]; use 780*r+68; ring
    · use 30*j+13; ring
  by_cases c : i+2 ≤ 6*L
  · rw [mid _ (by omega) (by omega),mid _ (by omega) (by omega),mid _ (by omega) (by omega)]
    convert hi_step (6*j+i-1) using 2 <;> omega
  by_cases d : 6*L+1 < i
  · rw [rev _ (by omega),rev _ (by omega),rev _ (by omega)]
    convert flip (hi_step (6*j+12*L+1-(i+2))) using 2 <;> congr 2 <;> omega
  rcases (show i+2 = 6*L+1 ∨ i = 6*L+1 ∨ i = 6*L by omega) with h|h|h
  · rw [h,zero]
    unfold good
    use path j L (i+1)
    ring
  · rw [h,zero]
    unfold good
    use path j L (6*L+1+1)
    ring
  · rw [h,zero,mid _ (by omega) (by omega),rev _ (by omega)]
    rw [show 6*j+12*L+1-(6*L+2)=6*j+6*L-1 by omega]
    unfold good
    use 2*hi (6*j+6*L-1)
    ring

def radius (r : ℕ) := 132*level r + 144

/-- A concrete lower bound for all radii, with the O(sqrt X) error made explicit. -/
theorem packing (X : ℕ) (hX : 60732 ≤ X) :
    ∃ (K : ℕ) (a : ℕ → ℤ),
      91*(X:ℤ) ≤ 88*(K:ℤ) + 70000*X.sqrt ∧
      Set.InjOn a (Set.Iio K) ∧
      Set.MapsTo a (Set.Iio K) (Set.Icc (-(X:ℤ)) X) ∧
      ∀ i : ℕ, i+2 < K → IsSquare ((a (i+1))^2-4*a i*a (i+2)) := by
  let P (k : ℕ) := radius k ≤ X
  let : DecidablePred P := fun k => inferInstanceAs (Decidable (radius k ≤ X))
  have ok : P 1 := by unfold P radius level; norm_num; omega
  let r := Nat.findGreatest P X
  have hr : radius r ≤ X := Nat.findGreatest_spec (P:=P) (by omega : 1 ≤ X) ok
  have hpos : 1 ≤ r := by
    by_contra! h
    exact Nat.findGreatest_is_greatest (P:=P) h (by omega) ok
  have hl : (220*r)*(220*r) ≤ X := by
    unfold radius level at hr
    exact_mod_cast (show (220*(r:ℤ))*(220*(r:ℤ)) ≤ (X:ℤ) by nlinarith)
  have bound := Nat.le_sqrt.mpr hl
  have hlt : (X:ℤ) < radius (r+1) := by
    have := Nat.sqrt_le_self X
    exact lt_of_not_ge (Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self r) (by omega))
  let j := level r
  let L := 3*j/8
  let N := 132*j+144
  have hj : 459 ≤ j := by unfold j level; nlinarith [(show (1:ℤ) ≤ r by omega)]
  have he : N ≤ X := hr
  have hn : N=132*j+144 := rfl
  have hL : L=3*j/8 := rfl
  let K := (N-22+12*L).toNat
  have hk : (K:ℤ)=N-22+12*L := by unfold K; omega
  let a (i : ℕ) := path j L (24-N+i)
  have interval (i : ℕ) (h : i ∈ Set.Iio K) :
      24-N+(i:ℤ) ∈ Set.Icc (24-(132*j+144)) (12*L+1) := by
    change i<K at h
    constructor <;> omega
  refine ⟨K,a,?_,?_,?_,?_⟩
  · have hs : radius (r+1) = N+102960*(r:ℤ)+60456 := by
      unfold radius N j level
      push_cast
      ring
    omega
  · intro i hi' k hk' h
    have := path_inj j L (by omega) hL (interval i hi') (interval k hk') h
    omega
  · intro i hi'
    obtain ⟨u,v⟩ := path_range j L (by omega) hL (interval i hi')
    change path j L (24-N+i) ∈ Set.Icc (-(X:ℤ)) X
    constructor <;> omega
  · intro i _
    change good (a i) (a (i+1)) (a (i+2))
    unfold a
    push_cast
    simpa only [add_assoc] using step r j L (24-N+i) rfl (by omega)

end Lozio
