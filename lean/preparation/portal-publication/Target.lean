import Mathlib

abbrev RankOneIteration.Letter := Fin 2
abbrev RankOneIteration.Word := List RankOneIteration.Letter
abbrev RankOneIteration.Morphism := RankOneIteration.Letter → RankOneIteration.Word

def RankOneIteration.parikh (w : RankOneIteration.Word) : RankOneIteration.Letter → ℕ :=
  fun c => w.count c

def RankOneIteration.subst {α β : Type*} (f : α → List β) (w : List α) : List β :=
  w.flatMap f

def RankOneIteration.image {α : Type*} (f : α → List α) : ℕ → α → List α
  | 0, c => [c]
  | k + 1, c => RankOneIteration.subst f (RankOneIteration.image f k c)

def RankOneIteration.Nonerasing (f : RankOneIteration.Morphism) : Prop :=
  ∀ c, 0 < (f c).length

def RankOneIteration.Prolongable (f : RankOneIteration.Morphism) : Prop :=
  ∃ v : RankOneIteration.Word, v ≠ [] ∧ f 0 = 0 :: v

def RankOneIteration.Primitive (f : RankOneIteration.Morphism) : Prop :=
  ∃ k, 0 < k ∧ ∀ c b, b ∈ RankOneIteration.image f k c

/-- The incidence matrix has determinant zero and nonerasing images give positive rank. -/
def RankOneIteration.RankOne (f : RankOneIteration.Morphism) : Prop :=
  RankOneIteration.parikh (f 0) 0 * RankOneIteration.parikh (f 1) 1 =
    RankOneIteration.parikh (f 1) 0 * RankOneIteration.parikh (f 0) 1

def RankOneIteration.AbelianEq (u v : RankOneIteration.Word) : Prop :=
  RankOneIteration.parikh u = RankOneIteration.parikh v

def RankOneIteration.Blocks (w : RankOneIteration.Word) (P : RankOneIteration.Letter → ℕ) :
    Prop :=
  ∃ bs : List RankOneIteration.Word, bs.flatten = w ∧ bs ≠ [] ∧
    ∀ b ∈ bs, b ≠ [] ∧ RankOneIteration.parikh b = P

def RankOneIteration.OriginalCyclicBlockWitness (f : RankOneIteration.Morphism) (K : ℕ) :
    Prop :=
  ∃ u v u' v' : RankOneIteration.Word,
    RankOneIteration.image f K 0 = u ++ v ∧ RankOneIteration.image f K 1 = u' ++ v' ∧
      RankOneIteration.AbelianEq u u' ∧
      ∃ P, RankOneIteration.Blocks (v ++ u) P ∧ RankOneIteration.Blocks (v' ++ u') P

def RankOneIteration.factor (x : ℕ → RankOneIteration.Letter) (i n : ℕ) :
    RankOneIteration.Word :=
  (List.range n).map fun j => x (i + j)

def RankOneIteration.UltimatelyAbelianPeriodic (x : ℕ → RankOneIteration.Letter) : Prop :=
  ∃ r p : ℕ, 0 < p ∧ ∀ j,
    RankOneIteration.AbelianEq (RankOneIteration.factor x (r + j * p) p)
      (RankOneIteration.factor x r p)

/-- Every iterate of the prolongation letter is a prefix of the generated word. -/
def RankOneIteration.IsFixedWord (f : RankOneIteration.Morphism)
    (x : ℕ → RankOneIteration.Letter) : Prop :=
  ∀ k, RankOneIteration.factor x 0 (RankOneIteration.image f k 0).length =
    RankOneIteration.image f k 0

def wishpool_target_prop : Prop :=
  ∃ bound : RankOneIteration.Word × RankOneIteration.Word → ℕ,
    Computable bound ∧
      ∀ (f : RankOneIteration.Morphism),
        RankOneIteration.Nonerasing f → RankOneIteration.Prolongable f →
        RankOneIteration.Primitive f → RankOneIteration.RankOne f →
        ∀ (x : ℕ → RankOneIteration.Letter), RankOneIteration.IsFixedWord f x →
          (RankOneIteration.UltimatelyAbelianPeriodic x ↔
            ∃ K : ℕ, 1 ≤ K ∧ K ≤ bound (f 0, f 1) ∧
              RankOneIteration.OriginalCyclicBlockWitness f K)
