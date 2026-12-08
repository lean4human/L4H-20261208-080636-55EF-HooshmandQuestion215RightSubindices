import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.SetTheory.Cardinal.Order

open scoped Pointwise

universe u

/-- A later choice avoids the right translate of the left difference set by any earlier choice. -/
def Hooshmand215.Greedy {G : Type u} [Group G] {ι : Type*} [LT ι]
    (A : Set G) (f : ι → G) : Prop :=
  ∀ ⦃i j : ι⦄, i < j → f j ∉ (A⁻¹ * A) * {f i}

/-- The right translates of the left difference set cover the group. -/
def Hooshmand215.Covers {G : Type u} [Group G] {ι : Type*} (A : Set G) (f : ι → G) : Prop :=
  ∀ x : G, ∃ i : ι, x ∈ (A⁻¹ * A) * {f i}

/-- A finite RSFA run stops at its first covering index N. -/
def Hooshmand215.FiniteRun {G : Type u} [Group G]
    (A : Set G) (N : ℕ) (f : Fin (N + 1) → G) : Prop :=
  Hooshmand215.Greedy A f ∧ Hooshmand215.Covers A f ∧
    ∀ n : Fin (N + 1), n.val < N → ∃ x : G, ∀ i ≤ n, x ∉ (A⁻¹ * A) * {f i}

/-- An infinite RSFA run obeys the selection rule and never stops at a finite prefix. -/
def Hooshmand215.InfiniteRun {G : Type u} [Group G] (A : Set G) (f : ℕ → G) : Prop :=
  Hooshmand215.Greedy A f ∧ ∀ n : ℕ, ∃ x : G, ∀ i ≤ n, x ∉ (A⁻¹ * A) * {f i}

/-- The product AB is direct, expressed by the compatibility of distinct right choices. -/
def Hooshmand215.Direct {G : Type u} [Group G] (A B : Set G) : Prop :=
  B.Pairwise fun b c => c ∉ (A⁻¹ * A) * {b}

/-- A right subfactor is an inclusion-maximal set B for which AB is direct. -/
def Hooshmand215.IsRightSubfactor {G : Type u} [Group G] (A B : Set G) : Prop :=
  Maximal (Hooshmand215.Direct A) B

def Hooshmand215.RightSubfactorCards {G : Type u} [Group G] (A : Set G) : Set Cardinal.{u} :=
  {κ | ∃ B : Set G, Hooshmand215.IsRightSubfactor A B ∧ Cardinal.mk B = κ}

noncomputable def Hooshmand215.RightLowerSubindex {G : Type u} [Group G]
    (A : Set G) : Cardinal.{u} :=
  sInf (Hooshmand215.RightSubfactorCards A)

noncomputable def Hooshmand215.RightUpperSubindex {G : Type u} [Group G]
    (A : Set G) : Cardinal.{u} :=
  sSup (Hooshmand215.RightSubfactorCards A)

/-- Hooshmand, arXiv:2604.08724v1, Question 2.15. -/
def wishpool_target_prop : Prop :=
  ∀ (G : Type u) [Group G] (A : Set G),
    (∀ (N : ℕ) (f : Fin (N + 1) → G), ¬ Hooshmand215.FiniteRun A N f) →
    (∀ f : ℕ → G, Hooshmand215.InfiniteRun A f → Hooshmand215.Covers A f) →
    Hooshmand215.RightLowerSubindex A = Cardinal.aleph0 ∧
      Hooshmand215.RightUpperSubindex A = Cardinal.aleph0
