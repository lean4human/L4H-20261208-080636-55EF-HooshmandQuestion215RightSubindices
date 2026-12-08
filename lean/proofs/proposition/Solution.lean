import Target
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Basic

open scoped Pointwise
open Hooshmand215

universe u

private theorem existsRightSubfactor {G : Type u} [Group G] (A : Set G) :
    ∃ B, IsRightSubfactor A B := by
  apply zorn_subset {B | Direct A B}
  intro chain hchain ordered
  refine ⟨⋃₀ chain, ?_, fun B hB => Set.subset_sUnion_of_mem hB⟩
  intro b hb c hc hne
  obtain ⟨B, hB, hb⟩ := Set.mem_sUnion.mp hb
  obtain ⟨C, hC, hc⟩ := Set.mem_sUnion.mp hc
  rcases ordered.total hB hC with hBC | hCB
  · exact hchain hC (hBC hb) hc hne
  · exact hchain hB hb (hCB hc) hne

private theorem memTranslateSymm {G : Type u} [Group G] {A : Set G} {x y : G}
    (h : y ∈ (A⁻¹ * A) * {x}) : x ∈ (A⁻¹ * A) * {y} := by
  obtain ⟨d, hd, z, hz, hdz⟩ := Set.mem_mul.mp h
  rw [Set.mem_singleton_iff] at hz
  subst z
  have hdInv : d⁻¹ ∈ A⁻¹ * A := by
    have hd' := Set.inv_mem_inv.mpr hd
    rwa [mul_inv_rev, inv_inv] at hd'
  exact Set.mem_mul.mpr ⟨d⁻¹, hdInv, y, by simp, by rw [← hdz, ← mul_assoc,
    inv_mul_cancel, one_mul]⟩

private theorem coversRightSubfactor {G : Type u} [Group G] {A B : Set G}
    (hB : IsRightSubfactor A B) (hA : A.Nonempty) :
    ∀ x : G, ∃ b ∈ B, x ∈ (A⁻¹ * A) * {b} := by
  classical
  intro x
  by_contra hx
  have miss (b : G) (hb : b ∈ B) : x ∉ (A⁻¹ * A) * {b} :=
    fun h => hx ⟨b, hb, h⟩
  have inserted : Direct A (insert x B) := by
    intro b hb c hc hne
    rcases Set.mem_insert_iff.mp hb with hbx | hb'
    · subst b
      rcases Set.mem_insert_iff.mp hc with hcx | hc'
      · exact (hne hcx.symm).elim
      · exact fun h => miss c hc' (memTranslateSymm h)
    · rcases Set.mem_insert_iff.mp hc with hcx | hc'
      · subst c
        exact miss b hb'
      · exact hB.prop hb' hc' hne
  obtain ⟨a, ha⟩ := hA
  have hone : (1 : G) ∈ A⁻¹ * A :=
    Set.mem_mul.mpr ⟨a⁻¹, Set.inv_mem_inv.mpr ha, a, ha, inv_mul_cancel a⟩
  exact miss x (hB.mem_of_prop_insert inserted)
    (Set.mem_mul.mpr ⟨1, hone, x, by simp, one_mul x⟩)

private theorem greedyOfInjective {G : Type u} [Group G] {A B : Set G}
    {ι : Type*} [Preorder ι] {f : ι → G} (hB : Direct A B)
    (hf : Function.Injective f) (hmem : ∀ i, f i ∈ B) : Greedy A f :=
  fun {i j} hij => hB (hmem i) (hmem j) (fun h => hij.ne (hf h))

/-- Under the hypotheses of Question 2.15 both right subindices are aleph-zero. -/
theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro G group A noFinite allMaximal
  have hA : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst A
    have run : InfiniteRun (∅ : Set G) (fun _ => (1 : G)) := by
      exact ⟨fun _ => by simp, fun _ => ⟨1, fun _ _ => by simp⟩⟩
    obtain ⟨i, hi⟩ := allMaximal _ run 1
    simp at hi
  have cards (B : Set G) (hB : IsRightSubfactor A B) : Cardinal.mk B = Cardinal.aleph0 := by
    rcases finite_or_infinite B with hfinite | hinfinite
    · obtain ⟨b, hb, _⟩ := coversRightSubfactor hB hA 1
      let : Nonempty B := ⟨⟨b, hb⟩⟩
      let := Fintype.ofFinite B
      obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero : Fintype.card B ≠ 0)
      let e : Fin (N + 1) ≃ B := (Fintype.equivFinOfCardEq hN).symm
      let f : Fin (N + 1) → G := fun i => (e i).val
      have legal : Greedy A f :=
        greedyOfInjective hB.prop (Subtype.val_injective.comp e.injective)
          (fun i => (e i).property)
      refine (noFinite N f ⟨legal, ?_, ?_⟩).elim
      · intro x
        obtain ⟨y, hy, hxy⟩ := coversRightSubfactor hB hA x
        obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
        refine ⟨i, ?_⟩
        simpa only [f, hi] using hxy
      · intro n hn
        let next : Fin (N + 1) := ⟨n.val + 1, Nat.succ_lt_succ hn⟩
        exact ⟨f next, fun i hi => legal (j := next) (Nat.lt_succ_of_le hi)⟩
    · let e := Infinite.natEmbedding B
      let f : ℕ → G := fun i => (e i).val
      have hf : Function.Injective f := Subtype.val_injective.comp e.injective
      have legal := greedyOfInjective hB.prop hf (fun i => (e i).property)
      have cover := allMaximal f ⟨legal,
        fun n => ⟨f (n + 1), fun i hi => legal (Nat.lt_succ_of_le hi)⟩⟩
      have range_eq : Set.range f = B := by
        refine Set.Subset.antisymm (by rintro _ ⟨i, rfl⟩; exact (e i).property) ?_
        intro b hb
        obtain ⟨i, hi⟩ := cover b
        have heq : f i = b := by
          by_contra hne
          exact hB.prop (e i).property hb hne hi
        exact ⟨i, heq⟩
      simpa only [range_eq, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0] using
        Cardinal.mk_range_eq_of_injective hf
  obtain ⟨B, hB⟩ := existsRightSubfactor A
  have cardSet : RightSubfactorCards A = {Cardinal.aleph0} := by
    ext κ
    constructor
    · rintro ⟨C, hC, rfl⟩
      exact Set.mem_singleton_iff.mpr (cards C hC)
    · intro h
      exact ⟨B, hB, (cards B hB).trans (Set.mem_singleton_iff.mp h).symm⟩
  unfold RightLowerSubindex RightUpperSubindex
  simp only [cardSet, csInf_singleton, csSup_singleton, and_self]
