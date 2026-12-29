import Mathlib

namespace LonelyRunnerDeletion

private theorem exists_denominator {m r : ℕ} (hm : 3 ≤ m) (hr : 0 < r)
    (hhalf : 2 * r ≤ m) :
    ∃ d : ℕ, m + r + 1 ≤ d ∧ d < 2 * m ∧ r.Coprime d := by
  by_cases heq : m = 2 * r
  · refine ⟨3 * r + 1, by omega, by omega, ?_⟩
    exact (Nat.coprime_mul_right_add_right r 1 3).mpr (Nat.coprime_one_right r)
  · let x := 2 * m - 2
    let d := (x / r) * r + 1
    have hmod := Nat.mod_lt x hr
    have hdiv := Nat.mod_add_div x r
    have hd : d + x % r = 2 * m - 1 := by
      dsimp only [d]
      rw [mul_comm (x / r) r]
      dsimp only [x] at hdiv ⊢
      omega
    refine ⟨d, by omega, by omega, ?_⟩
    exact (Nat.coprime_mul_right_add_right r 1 (x / r)).mpr (Nat.coprime_one_right r)

private theorem inverse_residues {m r a d : ℕ}
    (hr : 0 < r) (hd : m + r + 1 ≤ d) (hma : a * r ≡ 1 [MOD d])
    {i : ℕ} (hi₁ : 1 ≤ i) (him : i ≤ m) (hir : i ≠ r) :
    2 ≤ i * a % d ∧ 2 + i * a % d ≤ d := by
  let x := i * a % d
  have hin : i < d := by omega
  have hrn : r < d := by omega
  have hx : x < d := Nat.mod_lt _ (by omega)
  have hmul : r * x ≡ i [MOD d] := calc
    r * x ≡ r * (i * a) [MOD d] := (Nat.mod_modEq _ _).mul_left r
    _ = i * (a * r) := by ac_rfl
    _ ≡ i * 1 [MOD d] := hma.mul_left i
    _ = i := Nat.mul_one _
  have hx₀ : x ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul
    have h := hmul.symm
    rw [Nat.ModEq, Nat.mod_eq_of_lt hin, Nat.zero_mod] at h
    omega
  have hx₁ : x ≠ 1 := by
    intro hone
    rw [hone, mul_one, Nat.ModEq, Nat.mod_eq_of_lt hrn, Nat.mod_eq_of_lt hin] at hmul
    exact hir hmul.symm
  have hxlast : x + 1 ≠ d := by
    intro hlast
    have h := hmul.add_right r
    rw [← Nat.mul_succ, show x.succ = d from hlast] at h
    have hzero : r * d ≡ 0 [MOD d] := (dvd_mul_left d r).modEq_zero_nat
    have hid := h.symm.trans hzero
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : i + r < d), Nat.zero_mod] at hid
    omega
  change 2 ≤ x ∧ 2 + x ≤ d
  omega

/-- A rational time with a single strict lower bound for every retained speed.
The paper asks for the range m = n - 1 ≥ 4; the same proof covers m = 3. -/
theorem exists_rational_deletion_witness (m r : ℕ) (hm : 3 ≤ m) (hr : 0 < r) (hrm : r < m) :
    ∃ a d k : ℕ, 0 < a ∧ a < d ∧ d < k * m ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ m → i ≠ r → k ≤ i * a % d ∧ k + i * a % d ≤ d := by
  by_cases hhalf : 2 * r ≤ m
  · obtain ⟨d, hd₁, hd₂, hdcp⟩ := exists_denominator hm hr hhalf
    have hdpos : 1 < d := by omega
    obtain ⟨a, had, har⟩ := Nat.exists_mul_mod_eq_one_of_coprime hdcp hdpos
    have ha : 0 < a := by
      by_contra! h
      have hz : a = 0 := by omega
      simp [hz] at har
    have har' : a * r ≡ 1 [MOD d] := by
      change a * r % d = 1 % d
      rw [mul_comm, har, Nat.mod_eq_of_lt hdpos]
    exact ⟨a, d, 2, ha, had, hd₂, fun i hi him hir => inverse_residues hr hd₁ har' hi him hir⟩
  · refine ⟨1, r, 1, by omega, by omega, by simpa using hrm, ?_⟩
    intro i hi him hir
    simp only [mul_one]
    have hrem := Nat.mod_lt i hr
    have hnonzero : i % r ≠ 0 := by
      intro hzero
      have hdiv : r ∣ i := Nat.dvd_of_mod_eq_zero hzero
      obtain ⟨j, rfl⟩ := hdiv
      have hj : 2 ≤ j := by
        by_contra! hj
        interval_cases j <;> simp_all
      have hlarge := Nat.mul_le_mul_left r hj
      omega
    omega

/-- An affirmative answer to Zhang's Question 8.4.
The distance is computed with Lean's nearest-integer function. -/
theorem deletion_strict_loneliness (n r : ℕ) (hn : 4 ≤ n) (hr : 0 < r) (hrn : r ≤ n - 2) :
    ∃ t ε : ℝ, 0 < t ∧ t < 1 ∧ 1 / ((n - 1 : ℕ) : ℝ) < ε ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ n - 1 → i ≠ r → ε ≤ |(i : ℝ) * t - round ((i : ℝ) * t)| := by
  let m := n - 1
  obtain ⟨a, d, k, ha, had, hdk, hw⟩ :=
    exists_rational_deletion_witness m r (by dsimp [m]; omega) hr (by dsimp [m]; omega)
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  refine ⟨(a : ℝ) / d, (k : ℝ) / d, div_pos (by exact_mod_cast ha) hdpos,
    (div_lt_one hdpos).mpr (by exact_mod_cast had), ?_, ?_⟩
  · change 1 / (m : ℝ) < (k : ℝ) / d
    rw [div_lt_div_iff₀ hmpos hdpos]
    simpa using (show (d : ℝ) < (k : ℝ) * (m : ℝ) by exact_mod_cast hdk)
  · intro i hi him hir
    have hiBounds := hw i hi him hir
    have hmin : k ≤ min (i * a % d) (d - i * a % d) := by
      exact le_min hiBounds.1 (by omega)
    rw [← mul_div_assoc, ← Nat.cast_mul, abs_sub_round_div_natCast_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmin) hdpos.le

/-- The strict bound is false at n = 3, where the only retained speed is 2. -/
theorem three_boundary (t : ℝ) : |(2 : ℝ) * t - round ((2 : ℝ) * t)| ≤ 1 / 2 :=
  abs_sub_round _

end LonelyRunnerDeletion

#print axioms LonelyRunnerDeletion.exists_rational_deletion_witness
#print axioms LonelyRunnerDeletion.deletion_strict_loneliness
#print axioms LonelyRunnerDeletion.three_boundary
