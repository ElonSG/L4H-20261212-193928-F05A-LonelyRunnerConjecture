import Target
import LonelyRunnerDeletion

namespace LonelyRunnerDeletion

/-- The frozen circle-distance conclusion, with strict slack, for a runner
whose signed relative speeds have magnitudes among the retained integers. -/
theorem strict_frozen_distance_of_deletion {n r : ℕ}
    (hn : 3 ≤ n) (hr : 0 < r) (hrn : r < n)
    (speed : Fin n ↪ ℝ) (i : Fin n)
    (hrelative : ∀ j : Fin n, j ≠ i →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ k ≠ r ∧
        (speed j - speed i = (k : ℝ) ∨ speed i - speed j = (k : ℝ))) :
    ∃ t : ℝ, 0 ≤ t ∧
      ∀ j : Fin n, j ≠ i →
        (1 : ℝ) / (n : ℝ) <
          dist ((t * speed i : ℝ) : UnitAddCircle) ((t * speed j : ℝ) : UnitAddCircle) := by
  obtain ⟨t, ε, ht, _, hε, hretained⟩ :=
    deletion_strict_loneliness (n+1) r (by omega) hr (by omega)
  simp only [Nat.add_sub_cancel] at hε hretained
  refine ⟨t, ht.le, fun j hji => hε.trans_le ?_⟩
  obtain ⟨k, hk, hkn, hkr, hdiff⟩ := hrelative j hji
  have hDistance (a b : ℝ) (h : a - b = (k : ℝ)) :
      dist ((t * a : ℝ) : UnitAddCircle) ((t * b : ℝ) : UnitAddCircle) =
        |(k : ℝ) * t - round ((k : ℝ) * t)| := by
    have htDiff : t * a - t * b = (k : ℝ) * t := by
      rw [← mul_sub, h, mul_comm]
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, htDiff, UnitAddCircle.norm_eq]
  rcases hdiff with hji' | hij'
  · rw [dist_comm, hDistance _ _ hji']
    exact hretained k hk hkn hkr
  · rw [hDistance _ _ hij']
    exact hretained k hk hkn hkr

end LonelyRunnerDeletion

#print axioms LonelyRunnerDeletion.strict_frozen_distance_of_deletion
