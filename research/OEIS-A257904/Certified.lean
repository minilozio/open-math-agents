import Sparse
/-! Exact worst first-hit times over all nonnegative starts for A257904.
Lozio -/
namespace Lozio

def Sharp (t : ℤ) (N : ℕ) (a d : ℤ) : Prop :=
  (∀ x y, 0 ≤ x → 0 ≤ y → Hit x y t N) ∧
  0 ≤ a ∧ 0 ≤ d ∧ ¬ Hit a d t (N-1)

lemma exact_time {t a d : ℤ} {n : ℕ} (ht : t ≠ 0) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : sparse t n = true) (hmiss : checkPair t a d n = false) :
    Sharp t (n+1) a d := by
  refine ⟨(sparse_at t ht n).mp h,ha,hd,?_⟩
  change ¬Hit a d t n
  rw [← pair_correct,hmiss]
  decide

set_option maxHeartbeats 12800000 in
theorem neg1 : Sharp (-1) 13 9 2 := by
  have hc : sparse (-1) 12 = true := by decide +kernel
  exact exact_time (by decide : ((-1):ℤ) ≠ 0) (by decide) (by decide) hc (by decide +kernel)

set_option maxHeartbeats 12800000 in
theorem pos1 : Sharp 1 3 2 2 := by
  have hc : sparse 1 2 = true := by decide +kernel
  exact exact_time (by decide : (1:ℤ) ≠ 0) (by decide) (by decide) hc (by decide +kernel)

set_option maxHeartbeats 12800000 in
theorem pos2 : Sharp 2 7 4 4 := by
  have hc : sparse 2 6 = true := by decide +kernel
  exact exact_time (by decide : (2:ℤ) ≠ 0) (by decide) (by decide) hc (by decide +kernel)

set_option maxHeartbeats 12800000 in
theorem pos3 : Sharp 3 9 6 4 := by
  have hc : sparse 3 8 = true := by decide +kernel
  exact exact_time (by decide : (3:ℤ) ≠ 0) (by decide) (by decide) hc (by decide +kernel)

set_option maxHeartbeats 12800000 in
theorem pos4 : Sharp 4 11 7 2 := by
  have hc : sparse 4 10 = true := by decide +kernel
  exact exact_time (by decide : (4:ℤ) ≠ 0) (by decide) (by decide) hc (by decide +kernel)

set_option maxHeartbeats 12800000 in
theorem pos5 : Sharp 5 17 12 6 := by
  have hc : sparse 5 16 = true := by decide +kernel
  exact exact_time (by decide : (5:ℤ) ≠ 0) (by decide) (by decide) hc (by decide +kernel)

set_option maxHeartbeats 12800000 in
theorem pos6 : Sharp 6 14 11 8 := by
  have hc : sparse 6 13 = true := by decide +kernel
  exact exact_time (by decide : (6:ℤ) ≠ 0) (by decide) (by decide) hc (by decide +kernel)

set_option maxHeartbeats 12800000 in
theorem pos7 : Sharp 7 14 16 8 := by
  have hc : sparse 7 13 = true := by decide +kernel
  exact exact_time (by decide : (7:ℤ) ≠ 0) (by decide) (by decide) hc (by decide +kernel)

set_option maxHeartbeats 12800000 in
theorem pos8 : Sharp 8 18 23 10 := by
  have hc : sparse 8 17 = true := by decide +kernel
  exact exact_time (by decide : (8:ℤ) ≠ 0) (by decide) (by decide) hc (by decide +kernel)

set_option maxHeartbeats 12800000 in
theorem pos9 : Sharp 9 20 19 2 := by
  have hc : sparse 9 19 = true := by decide +kernel
  exact exact_time (by decide : (9:ℤ) ≠ 0) (by decide) (by decide) hc (by decide +kernel)

set_option maxHeartbeats 12800000 in
theorem pos10 : Sharp 10 28 28 13 := by
  have hc : sparse 10 27 = true := by decide +kernel
  exact exact_time (by decide : (10:ℤ) ≠ 0) (by decide) (by decide) hc (by decide +kernel)

theorem sharp_cases :
    Sharp (-1) 13 9 2 ∧
    Sharp 1 3 2 2 ∧
    Sharp 2 7 4 4 ∧
    Sharp 3 9 6 4 ∧
    Sharp 4 11 7 2 ∧
    Sharp 5 17 12 6 ∧
    Sharp 6 14 11 8 ∧
    Sharp 7 14 16 8 ∧
    Sharp 8 18 23 10 ∧
    Sharp 9 20 19 2 ∧
    Sharp 10 28 28 13 :=
  ⟨neg1, pos1, pos2, pos3, pos4, pos5, pos6, pos7, pos8, pos9, pos10⟩

end Lozio
