import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

abbrev L4HMultipartiteTightness.JointIndex (n d : ℕ) := Fin n → ZMod d

abbrev L4HMultipartiteTightness.JointMatrix (n d : ℕ) :=
  Matrix (L4HMultipartiteTightness.JointIndex n d)
    (L4HMultipartiteTightness.JointIndex n d) ℂ

/-- The winning output, with parties indexed from zero. -/
noncomputable def L4HMultipartiteTightness.winningOutcome {n d : ℕ} [NeZero n]
    (x y : L4HMultipartiteTightness.JointIndex n d) :
    L4HMultipartiteTightness.JointIndex n d :=
  fun k => if k = 0 then ∑ i, x i else y k - y 0

private noncomputable def L4HMultipartiteTightness.tensorMatrix {n d : ℕ}
    (u : Fin n → ZMod d → ZMod d → Matrix (ZMod d) (ZMod d) ℂ)
    (x : L4HMultipartiteTightness.JointIndex n d)
    (y : L4HMultipartiteTightness.JointIndex n d) :
    L4HMultipartiteTightness.JointMatrix n d :=
  fun i j => ∏ k, u k (x k) (y k) (i k) (j k)

/-- The uniform average of the winning outcome probabilities. -/
noncomputable def L4HMultipartiteTightness.score {n d : ℕ}
    [NeZero n] [NeZero d] [Fintype (L4HMultipartiteTightness.JointIndex n d)]
    [DecidableEq (L4HMultipartiteTightness.JointIndex n d)]
    (ρ : L4HMultipartiteTightness.JointMatrix n d)
    (u : Fin n → ZMod d → ZMod d → Matrix (ZMod d) (ZMod d) ℂ)
    (p : L4HMultipartiteTightness.JointIndex n d →
      L4HMultipartiteTightness.JointMatrix n d) : ℝ :=
  ((d : ℝ) ^ (2 * n))⁻¹ *
    ∑ x, ∑ y,
      (Matrix.trace
        (L4HMultipartiteTightness.tensorMatrix u x y * ρ *
          (L4HMultipartiteTightness.tensorMatrix u x y)ᴴ *
          p (L4HMultipartiteTightness.winningOutcome x y))).re

/-- A fully separable operator is a finite sum of positive product operators. -/
def L4HMultipartiteTightness.IsFullySeparable {n d : ℕ}
    (a : L4HMultipartiteTightness.JointMatrix n d) : Prop :=
  ∃ k : ℕ, ∃ s : Fin k → Fin n → Matrix (ZMod d) (ZMod d) ℂ,
    (∀ j v, (s j v).PosSemidef) ∧
      ∀ i j, a i j = ∑ q, ∏ v, s q v (i v) (j v)

def L4HMultipartiteTightness.IsProjectiveMeasurement {n d : ℕ} [NeZero n] [NeZero d]
    [Fintype (L4HMultipartiteTightness.JointIndex n d)]
    [DecidableEq (L4HMultipartiteTightness.JointIndex n d)]
    (p : L4HMultipartiteTightness.JointIndex n d →
      L4HMultipartiteTightness.JointMatrix n d) : Prop :=
  (∀ b, IsStarProjection (p b)) ∧ ∑ b, p b = 1

private theorem L4HMultipartiteTightness.neZeroOfTwo (n : ℕ) (h : 2 ≤ n) : NeZero n :=
  NeZero.of_pos (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) h)

def wishpool_target_prop : Prop := by
  classical
  exact ∀ n d m : ℕ, (hn : 2 ≤ n) → (hd : 2 ≤ d) → m ≤ d ^ (n - 1) →
    letI : NeZero n := L4HMultipartiteTightness.neZeroOfTwo n hn
    letI : NeZero d := L4HMultipartiteTightness.neZeroOfTwo d hd
    ∃ (ρ : L4HMultipartiteTightness.JointMatrix n d)
      (u : Fin n → ZMod d → ZMod d → Matrix (ZMod d) (ZMod d) ℂ)
      (p : L4HMultipartiteTightness.JointIndex n d →
        L4HMultipartiteTightness.JointMatrix n d),
      (ρ.PosSemidef ∧ Matrix.trace ρ = 1) ∧
      (∀ k x y, u k x y ∈ Matrix.unitaryGroup (ZMod d) ℂ) ∧
      L4HMultipartiteTightness.IsProjectiveMeasurement p ∧
      ((Finset.univ.filter (fun b => L4HMultipartiteTightness.IsFullySeparable (p b))).card = d * m) ∧
      L4HMultipartiteTightness.score ρ u p = ((d : ℝ) ^ n - d * m + m) / (d : ℝ) ^ n
