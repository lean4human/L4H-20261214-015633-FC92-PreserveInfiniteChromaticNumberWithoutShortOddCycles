import Target
import PrefixGraph

open Set Cardinal

universe u

private def Erdos740.colors {V : Type u} (G : SimpleGraph V) : Set Cardinal.{u} :=
  {κ | κ ≤ Cardinal.mk V ∧
      ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

private theorem Erdos740.colors_self {V : Type u} (G : SimpleGraph V) :
    Cardinal.mk V ∈ Erdos740.colors G :=
  ⟨le_rfl, V, rfl, ⟨G.selfColoring⟩⟩

private theorem Erdos740.le_aleph0_of_coloring {V : Type u} (G : SimpleGraph V)
    (c : G.Coloring ℕ) : sInf (Erdos740.colors G) ≤ ℵ₀ := by
  by_cases h : ℵ₀ ≤ Cardinal.mk V
  · have lifted : G.Coloring (ULift.{u} ℕ) :=
      SimpleGraph.Coloring.mk (fun v => ⟨c v⟩) (fun {_ _} h eq => c.valid h (congrArg ULift.down eq))
    exact csInf_le' ⟨h, ULift.{u} ℕ, by simp, ⟨lifted⟩⟩
  · exact (csInf_le' (Erdos740.colors_self G)).trans (le_of_not_ge h)

private theorem Erdos740.aleph0_lt_of_no_coloring {V : Type u} (G : SimpleGraph V)
    (hc : G.Coloring ℕ → False) : ℵ₀ < sInf (Erdos740.colors G) := by
  by_contra! hs
  have hmem : sInf (Erdos740.colors G) ∈ Erdos740.colors G :=
    csInf_mem ⟨_, Erdos740.colors_self G⟩
  obtain ⟨_, C, hC, ⟨c⟩⟩ := hmem
  have hsmall : Cardinal.mk C ≤ Cardinal.mk (ULift.{u} ℕ) := by simpa [hC] using hs
  obtain ⟨embed⟩ := (Cardinal.le_def _ _).mp hsmall
  exact hc (SimpleGraph.Coloring.mk (fun x => (embed (c x)).down)
    (fun {v w} h eq => c.valid h (embed.injective (ULift.ext eq))))

private theorem Erdos740.disproof : ¬ wishpool_target_prop.{u} := by
  classical
  intro h
  let α := (Cardinal.ord (ℵ₁ : Cardinal.{u})).ToType
  let G := PrefixGraph.graph (α := α)
  have hα : ℵ₀ < Cardinal.mk α := by
    change ℵ₀ < Cardinal.mk (Cardinal.ord (ℵ₁ : Cardinal.{u})).ToType
    rw [Cardinal.mk_toType, Cardinal.card_ord]
    exact Cardinal.aleph0_lt_aleph_one
  have hG : ℵ₀ < sInf (Erdos740.colors G) :=
    Erdos740.aleph0_lt_of_no_coloring G (PrefixGraph.no_nat_coloring hα)
  obtain ⟨H, hsame, hnotri⟩ := h (PrefixGraph.Vertex α) G hG.le 3
  obtain ⟨c⟩ := PrefixGraph.subgraph_nat_coloring H hnotri
  have hH := Erdos740.le_aleph0_of_coloring H.coe c
  change sInf (Erdos740.colors H.coe) = sInf (Erdos740.colors G) at hsame
  exact hG.not_ge (hsame ▸ hH)

theorem wishpool_disproof : ¬ _root_.wishpool_target_prop := Erdos740.disproof
