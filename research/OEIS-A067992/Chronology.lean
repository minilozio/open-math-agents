import OMAReductions.R_oeis_a067992_R2

-- Lozio
-- Uses primality-free edge lemmas from the public R2 reduction.
namespace Lozio.A067992
open OMA.S_oeis_a067992 OMA.R_oeis_a067992_R2 Finset

def Greedy (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
    ∀ m, 0 < m → m < a k → ¬ Admissible a k m

/-- No earlier departure from w can overshoot u while u-w is fresh. -/
theorem before_departure {a : ℕ → ℕ} (g : Greedy a)
    {j u w : ℕ} (hj : a j = u) (hjw : a (j+1) = w)
    (l : ℕ) (hl : 0 < l) (hlj : l ≤ j) (hw : a (l-1) = w) :
    a l ≤ u := by
  by_contra! h
  have hu : 0 < u := hj ▸ positive g j
  obtain ⟨k,hk,hkl,he⟩ := collision ((g.2 l hl).2.2 u hu h)
  apply (g.2 (j+1) (by omega)).2.1 k hk (by omega)
  rw [he, hw, hjw, Nat.add_sub_cancel, hj, ratio_symm]

/-- Every coprime cell of the upper triangle forces an earlier high arrival.
    The second conjunct ensures this arrival precedes the first high exit. -/
theorem trapped {a : ℕ → ℕ} (g : Greedy a)
    {i j u w x : ℕ} (hi : 0 < i) (hij : i ≤ j)
    (hxi : a (i-1) = x) (hiu : a i = u)
    (hj : a j = u) (hjw : a (j+1) = w)
    (prim : ∀ k, 0 < k → k < i → Nat.Coprime (a k) (a (k-1)))
    (hw : w < u) (hx : u < x) (hc : Nat.Coprime x w) :
    (∃ k, 0 < k ∧ k < i ∧ a (k-1) = x ∧ a k = w) ∧
      (∀ l, 0 < l → l ≤ j → a (l-1) = w → a l ≤ u) := by
  have stop := before_departure g hj hjw
  refine ⟨?_, stop⟩
  have hwpos : 0 < w := hjw ▸ positive g (j+1)
  obtain ⟨k,hk,hki,he⟩ := collision ((g.2 i hi).2.2 w hwpos (by omega))
  rw [hxi] at he
  rcases primitive_unique (positive g _) (positive g _) hwpos (by omega : 0 < x)
    (prim k hk hki) hc.symm he with e | e
  · exact ⟨k,hk,hki,e.2,e.1⟩
  · have := stop k hk (by omega) e.2
    omega

/-- Each return following a departure is from a strictly larger vertex. -/
theorem larger_return {a : ℕ → ℕ} (g : Greedy a) {i j : ℕ}
    (hi : 0 < i) (hij : i < j) (same : a (i-1) = a j) :
    a i < a (j-1) := by
  rcases lt_trichotomy (a i) (a (j-1)) with h | h | h
  · exact h
  · exfalso
    apply (g.2 j (by omega)).2.1 i hi hij
    rw [h, same, ratio_symm]
  · obtain ⟨k,hk,hki,he⟩ := collision ((g.2 i hi).2.2 _ (positive g _) h)
    exfalso
    apply (g.2 j (by omega)).2.1 k hk (by omega)
    rw [he, same, ratio_symm]

end Lozio.A067992
