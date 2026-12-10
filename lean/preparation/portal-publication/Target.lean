import Mathlib

/-- A row of width k with q possible colors. -/
abbrev HardinA229530Target.Row (q k : ℕ) := Fin k → Fin q

/-- Consecutive columns in a single row. -/
def HardinA229530Target.horizontal : Finset (Fin 4 × Fin 4) :=
  Finset.univ.image fun j : Fin 3 => (j.castSucc, j.succ)

/-- One diagonal direction between adjacent rows. -/
def HardinA229530Target.antidiagonal : Finset (Fin 4 × Fin 4) :=
  Finset.univ.image fun j : Fin 3 => (j.succ, j.castSucc)

/-- Both diagonal directions between adjacent rows. -/
def HardinA229530Target.between : Finset (Fin 4 × Fin 4) :=
  HardinA229530Target.antidiagonal ∪ HardinA229530Target.antidiagonal.image Prod.swap

/-- Count the specified bonds whose two colors agree. -/
def HardinA229530Target.bondDefects {q k : ℕ}
    (E : Finset (Fin k × Fin k)) (r t : HardinA229530Target.Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def HardinA229530Target.tailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    HardinA229530Target.Row q k → List (HardinA229530Target.Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts =>
    HardinA229530Target.bondDefects V r t + HardinA229530Target.bondDefects H t t +
      HardinA229530Target.tailDefects H V t ts

def HardinA229530Target.defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (HardinA229530Target.Row q k) → ℕ
  | [] => 0
  | r :: rs => HardinA229530Target.bondDefects H r r + HardinA229530Target.tailDefects H V r rs

/-- Each smaller color must occur strictly earlier in the chosen order. -/
def HardinA229530Target.canonical {C : Type*} [LT C] {k : ℕ} (P : C → Fin k) : Prop :=
  ∀ i b, b < P i → ∃ j, j < i ∧ P j = b

/-- The literal one-defect count with row-major color introduction. -/
def HardinA229530Target.a (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin n × Fin 4 → Fin 3 =>
    @HardinA229530Target.canonical (Fin n × Fin 4)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold HardinA229530Target.canonical; infer_instance
  (Finset.univ.filter fun A : Fin n × Fin 4 → Fin 3 =>
    HardinA229530Target.defects HardinA229530Target.horizontal HardinA229530Target.between
      (List.ofFn fun i j => A (i, j)) = 1 ∧
    (@HardinA229530Target.canonical (Fin n × Fin 4)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

/-- The empirical OEIS A229530 recurrence at every index of at least six. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (HardinA229530Target.a (n + 6) : ℤ) =
      14 * HardinA229530Target.a (n + 5) - 57 * HardinA229530Target.a (n + 4) +
        56 * HardinA229530Target.a (n + 3) - 16 * HardinA229530Target.a (n + 2)
