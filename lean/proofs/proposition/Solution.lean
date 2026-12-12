-- trureturing-ref: fb2f07eb8e79f8517adb3660f01e3e01415920fc
import Target
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA240513Ladder

open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA240513Ladder (a equalBit result)
open PowerSeries

private theorem Ladder.sumAt {α : Type*} [Fintype α] [DecidableEq α] (A : α → Bool)
    (p : α) (b : Bool) :
    (∑ q : α, if q = p ∧ A q = b then (1 : ℕ) else 0) = equalBit (A p) b := by
  calc
    _ = ∑ q : α, if q = p then equalBit (A q) b else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : q = p <;> simp [h, equalBit]
    _ = _ := by simp

private theorem Ladder.eqNbrs_scan {n : ℕ} (A : Fin n × Fin 2 → Bool)
    (i : Fin n) (j : Fin 2) :
    eqNbrs A (i, j) =
      equalBit (A (i, j.rev)) (A (i, j)) +
        (if h : 0 < i.val then
          equalBit (A (⟨i.val - 1, by omega⟩, j)) (A (i, j)) else 0) +
        (if h : i.val + 1 < n then
          equalBit (A (⟨i.val + 1, h⟩, j)) (A (i, j)) else 0) := by
  classical
  let horizontal : Fin n × Fin 2 → Prop := fun q => q = (i, j.rev)
  let above : Fin n × Fin 2 → Prop := fun q => q.2 = j ∧ q.1.val + 1 = i.val
  let below : Fin n × Fin 2 → Prop := fun q => q.2 = j ∧ i.val + 1 = q.1.val
  let indicator (P : Fin n × Fin 2 → Prop) (q : Fin n × Fin 2) : ℕ :=
    if P q ∧ A q = A (i, j) then 1 else 0
  have hHorizontal (c : Fin 2) :
      (j.val + 1 = c.val ∨ c.val + 1 = j.val) ↔ c = j.rev := by
    fin_cases j <;> fin_cases c <;> decide
  have hRev : j ≠ j.rev := by
    fin_cases j <;> decide
  have hSplit :
      eqNbrs A (i, j) =
        ∑ q : Fin n × Fin 2, (indicator horizontal q + indicator above q + indicator below q) := by
    rw [eqNbrs, Finset.card_filter]
    apply Finset.sum_congr rfl
    rintro ⟨r, c⟩ _
    simp only [indicator, gridAdj, decide_eq_true_eq, hHorizontal, horizontal,
      above, below, Prod.mk.injEq]
    have hRow : i.val = r.val ↔ r = i := by rw [Fin.ext_iff, eq_comm]
    have hCol : j.val = c.val ↔ c = j := by rw [Fin.ext_iff, eq_comm]
    simp only [hRow, hCol]
    by_cases hBit : A (r, c) = A (i, j)
    · simp only [hBit, and_true]
      by_cases hc : c = j
      · subst c
        simp only [hRev, and_false, false_or, true_and, ite_false, zero_add]
        split_ifs <;> omega
      · simp [hc]
    · simp [hBit]
  rw [hSplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [← Ladder.sumAt A (i, j.rev) (A (i, j))]
      apply Finset.sum_congr rfl
      intro q _
      simp only [indicator, horizontal]
      split_ifs <;> rfl
    · by_cases h : 0 < i.val
      · let q₀ : Fin n × Fin 2 := (⟨i.val - 1, by omega⟩, j)
        have hAbove (q : Fin n × Fin 2) : above q ↔ q = q₀ := by
          rcases q with ⟨r, c⟩
          simp only [above, q₀, Prod.mk.injEq, Fin.ext_iff]
          omega
        simpa only [indicator, hAbove, dite_eq_left h, q₀] using
          (Ladder.sumAt A q₀ (A (i, j)))
      · rw [dite_eq_right h]
        apply Finset.sum_eq_zero
        intro q _
        have hFalse : ¬ above q := by
          intro hAbove
          have := hAbove.2
          omega
        simp [indicator, hFalse]
  · by_cases h : i.val + 1 < n
    · let q₀ : Fin n × Fin 2 := (⟨i.val + 1, h⟩, j)
      have hBelow (q : Fin n × Fin 2) : below q ↔ q = q₀ := by
        rcases q with ⟨r, c⟩
        simp only [below, q₀, Prod.mk.injEq, Fin.ext_iff]
        omega
      simpa only [indicator, hBelow, dite_eq_left h, q₀] using
        (Ladder.sumAt A q₀ (A (i, j)))
    · rw [dite_eq_right h]
      apply Finset.sum_eq_zero
      intro q _
      have hFalse : ¬ below q := by
        intro hBelow
        have := hBelow.2
        have := q.1.isLt
        omega
      simp [indicator, hFalse]

private theorem Ladder.same_count (n : ℕ) (hn : 0 < n) : ladder n = a n := by
  unfold ladder arrCount a
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change
    ((∀ p : Fin n × Fin 2, p.1.val = 0 → p.2.val = 0 → A p = false) ∧
      (∀ p : Fin n × Fin 2, eqNbrs A p ≠ 2)) ↔
    ((∃ i : Fin n, i.val = 0 ∧ A (i, 0) = false) ∧
      ∀ (i : Fin n) (j : Fin 2),
        equalBit (A (i, j.rev)) (A (i, j)) +
          (if h : 0 < i.val then
            equalBit (A (⟨i.val - 1, by omega⟩, j)) (A (i, j)) else 0) +
          (if h : i.val + 1 < n then
            equalBit (A (⟨i.val + 1, h⟩, j)) (A (i, j)) else 0) ≠ 2)
  constructor
  · rintro ⟨h₀, hNbrs⟩
    refine ⟨⟨⟨0, hn⟩, rfl, h₀ (⟨0, hn⟩, 0) rfl rfl⟩, ?_⟩
    intro i j
    rw [← Ladder.eqNbrs_scan]
    exact hNbrs (i, j)
  · rintro ⟨⟨i, hi, h₀⟩, hNbrs⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨r, c⟩ hr hc
      have hir : r = i := Fin.ext (hr.trans hi.symm)
      have hj : c = 0 := Fin.ext hc
      simpa only [hir, hj] using h₀
    · rintro ⟨r, c⟩
      rw [Ladder.eqNbrs_scan]
      exact hNbrs r c

private theorem Ladder.initialCoefficients (c : ℕ → ℤ)
    (hSeries : (1 - X) * (1 - X - 2 * X ^ 2 - X ^ 3 + X ^ 4) * PowerSeries.mk c =
      X * (2 - X) * (1 - X ^ 2 - 2 * X ^ 3))
    (hRecurrence : c 6 = 2 * c 5 + c 4 - c 3 - 2 * c 2 + c 1) :
    c 0 = 0 ∧ c 1 = 2 ∧ c 2 = 3 ∧ c 3 = 6 ∧ c 4 = 10 ∧ c 5 = 21 ∧ c 6 = 42 := by
  let F : PowerSeries ℤ := PowerSeries.mk c
  change (1 - X) * (1 - X - 2 * X ^ 2 - X ^ 3 + X ^ 4) * F =
      X * (2 - X) * (1 - X ^ 2 - 2 * X ^ 3) at hSeries
  have hl : (1 - X) * (1 - X - 2 * X ^ 2 - X ^ 3 + X ^ 4) * F =
      F - 2 * (F * X ^ 1) - F * X ^ 2 + F * X ^ 3 + 2 * (F * X ^ 4) - F * X ^ 5 := by ring
  have hr : (X * (2 - X) * (1 - X ^ 2 - 2 * X ^ 3) : PowerSeries ℤ) =
      2 * X - X ^ 2 - 2 * X ^ 3 - 3 * X ^ 4 + 2 * X ^ 5 := by ring
  rw [hl, hr] at hSeries
  have hCoefficient (n : ℕ) := congrArg (PowerSeries.coeff n) hSeries
  simp only [map_add, map_sub, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
    F, PowerSeries.coeff_mk] at hCoefficient
  have h₀ : c 0 = 0 := by simpa using hCoefficient 0
  have h₁ : c 1 = 2 := by simpa [h₀] using hCoefficient 1
  have h₂ : c 2 = 3 := by
    have h' := hCoefficient 2
    norm_num [h₀, h₁] at h'
    omega
  have h₃ : c 3 = 6 := by
    have h' := hCoefficient 3
    norm_num [h₀, h₁, h₂] at h'
    omega
  have h₄ : c 4 = 10 := by
    have h' := hCoefficient 4
    norm_num [h₀, h₁, h₂, h₃] at h'
    omega
  have h₅ : c 5 = 21 := by
    have h' := hCoefficient 5
    norm_num [h₀, h₁, h₂, h₃, h₄] at h'
    omega
  have h₆ : c 6 = 42 := by
    rw [hRecurrence, h₁, h₂, h₃, h₄, h₅]
    norm_num
  exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    Ladder.initialCoefficients (fun n => (a n : ℤ)) result.2 (result.1 6 (by decide))
  unfold wishpool_target_prop
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [Ladder.same_count n (by omega), Ladder.same_count (n - 1) (by omega),
      Ladder.same_count (n - 2) (by omega), Ladder.same_count (n - 3) (by omega),
      Ladder.same_count (n - 4) (by omega), Ladder.same_count (n - 5) (by omega)]
    exact result.1 n hn
  · have hSeries : (PowerSeries.mk (fun n : ℕ => if n = 0 then (0 : ℤ) else (ladder n : ℤ))) =
        PowerSeries.mk (fun n : ℕ => (a n : ℤ)) := by
      congr 1
      funext n
      by_cases hn : n = 0
      · simp [hn, h₀]
      · simp [hn, Ladder.same_count n (Nat.pos_of_ne_zero hn)]
    rw [hSeries]
    exact result.2
  · rw [Ladder.same_count 1 (by decide), Ladder.same_count 2 (by decide),
      Ladder.same_count 3 (by decide), Ladder.same_count 4 (by decide),
      Ladder.same_count 5 (by decide), Ladder.same_count 6 (by decide)]
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, by exact_mod_cast h₃,
      by exact_mod_cast h₄, by exact_mod_cast h₅, by exact_mod_cast h₆⟩
