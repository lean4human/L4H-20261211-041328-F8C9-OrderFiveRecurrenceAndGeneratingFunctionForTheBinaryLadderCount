import Mathlib

-- Section 1 (note.tex): orthogonal adjacency inside an n × k rectangle
-- (no wrapping, no diagonal adjacency). Cells are pairs (row, column).
def gridAdj {n k : ℕ} (p q : Fin n × Fin k) : Bool :=
  decide ((p.1.val = q.1.val ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
          (p.2.val = q.2.val ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)))

-- Number of orthogonal neighbors of cell p having the same value as p.
def eqNbrs {n k : ℕ} (A : Fin n × Fin k → Bool) (p : Fin n × Fin k) : ℕ :=
  (Finset.univ.filter (fun q => gridAdj p q = true ∧ A q = A p)).card

-- T(n,k) (A240519, Section 1 / Corollary 3): number of binary n × k arrays with the
-- first cell A(1,1) equal to zero (`false`) in which every cell has a number of
-- equal-valued orthogonal neighbors different from two.
def arrCount (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun A : Fin n × Fin k → Bool =>
    (∀ p : Fin n × Fin k, p.1.val = 0 → p.2.val = 0 → A p = false) ∧
    (∀ p : Fin n × Fin k, eqNbrs A p ≠ 2))).card

-- a_n (A240513): the two-column count, a_n = T(n,2), used for n ≥ 1.
def ladder (n : ℕ) : ℕ := arrCount n 2

-- Theorem 1: recurrence for n ≥ 6, the generating function identity (in the
-- equivalent polynomial-multiplied form, the denominator having degree-zero
-- coefficient 1), with the convention a_0 = 0, and the initial values.
def wishpool_target_prop : Prop :=
  (∀ n : ℕ, 6 ≤ n →
      (ladder n : ℤ) = 2 * ladder (n - 1) + ladder (n - 2) - ladder (n - 3)
        - 2 * ladder (n - 4) + ladder (n - 5)) ∧
  ((1 - PowerSeries.X) * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3
        + PowerSeries.X ^ 4) *
      PowerSeries.mk (fun n : ℕ => if n = 0 then (0 : ℤ) else (ladder n : ℤ)) =
    PowerSeries.X * (2 - PowerSeries.X) * (1 - PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3)) ∧
  (ladder 1 = 2 ∧ ladder 2 = 3 ∧ ladder 3 = 6 ∧ ladder 4 = 10 ∧ ladder 5 = 21 ∧
    ladder 6 = 42)
