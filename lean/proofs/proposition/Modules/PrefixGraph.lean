import Mathlib

open Set Cardinal

universe u

namespace PrefixGraph

variable {α : Type u} [LinearOrder α]

structure Vertex (α : Type u) [Preorder α] where
  level : α
  values : Iio level ↪ ℕ

def Before (a b : Vertex α) : Prop :=
  ∃ h : a.level < b.level, ∀ i : Iio a.level, a.values i = b.values ⟨i, i.property.trans h⟩

theorem before_lt {a b : Vertex α} (h : Before a b) : a.level < b.level := h.1

def graph : SimpleGraph (Vertex α) where
  Adj a b := Before a b ∨ Before b a
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun a h => (lt_irrefl a.level) (h.elim before_lt before_lt)⟩

theorem eq_of_predecessors {a b c : Vertex α} (ha : Before a c) (hb : Before b c)
    (h : a.level = b.level) : a = b := by
  obtain ⟨a, f⟩ := a
  obtain ⟨b, g⟩ := b
  change a = b at h
  subst b
  have heq : f = g := by
    ext x
    exact (ha.2 x).trans (hb.2 x).symm
  cases heq
  rfl

theorem before_trans {a b c : Vertex α} (ha : Before a b) (hb : Before b c) :
    Before a c := by
  refine ⟨ha.1.trans hb.1, fun i => ?_⟩
  exact (ha.2 i).trans (hb.2 ⟨i, i.property.trans ha.1⟩)

variable [WellFoundedLT α]

theorem no_nat_coloring (hα : Cardinal.mk α > ℵ₀) (C : (graph (α := α)).Coloring ℕ) :
    False := by
  classical
  let step (k : α) (previous : ∀ i, i < k → ℕ) : ℕ :=
    if h : Function.Injective (fun i : Iio k => previous i i.property) then
      C ⟨k, ⟨_, h⟩⟩
    else 0
  let f := wellFounded_lt.fix step
  have heq (k : α) : f k = step k (fun i _ => f i) := wellFounded_lt.fix_eq step k
  let nodeAt (k : α) (h : Function.Injective (fun i : Iio k => f i)) : Vertex α :=
    ⟨k, ⟨_, h⟩⟩
  have hf (k : α) (hk : Function.Injective (fun i : Iio k => f i)) : f k = C (nodeAt k hk) := by
    rw [heq]
    exact dite_eq_left hk
  have unequal {a b : α} (hab : a < b)
      (ha : Function.Injective (fun i : Iio a => f i))
      (hb : Function.Injective (fun i : Iio b => f i)) : f a ≠ f b := by
    rw [hf a ha, hf b hb]
    exact C.valid (show (graph (α := α)).Adj (nodeAt a ha) (nodeAt b hb) from
      Or.inl ⟨hab, fun _ => rfl⟩)
  have hprefix (k : α) : Function.Injective (fun i : Iio k => f i) := by
    refine (wellFounded_lt (α := α)).induction
      (C := fun j => Function.Injective (fun i : Iio j => f i)) k ?_
    intro j ih a b hab
    rcases lt_trichotomy a.val b.val with lt | eq | gt
    · exact False.elim (unequal lt (ih a.val (mem_Iio.mp a.property))
          (ih b.val (mem_Iio.mp b.property)) hab)
    · exact Subtype.ext eq
    · exact False.elim (unequal gt (ih b.val (mem_Iio.mp b.property))
          (ih a.val (mem_Iio.mp a.property)) hab.symm)
  have hinj : Function.Injective f := by
    intro a b h
    rcases lt_trichotomy a b with lt | eq | gt
    · exact False.elim (unequal lt (hprefix a) (hprefix b) h)
    · exact eq
    · exact False.elim (unequal gt (hprefix b) (hprefix a) h.symm)
  have hcard := Cardinal.mk_le_of_injective
    (f := fun a => (ULift.up (f a) : ULift.{u} ℕ))
    (fun a b eq => hinj (congrArg ULift.down eq))
  exact hα.not_ge (by simpa using hcard)

omit [WellFoundedLT α] in
theorem subgraph_nat_coloring (H : (graph (α := α)).Subgraph)
    (hnotri : ∀ (v : H.verts) (w : H.coe.Walk v v), w.IsCycle → Odd w.length → w.length > 3) :
    Nonempty (H.coe.Coloring ℕ) := by
  classical
  let earlier (x : H.verts) := ∃ a : H.verts, Before a.val x.val ∧ H.coe.Adj a x
  let color (x : H.verts) : ℕ :=
    if hx : earlier x then
      x.val.values ⟨(Classical.choose hx).val.level, (Classical.choose_spec hx).1.1⟩ + 1
    else 0
  have valid {s t : H.verts} (h : H.coe.Adj s t) (hst : Before s.val t.val) :
      color s ≠ color t := by
    have ht : earlier t := ⟨s, hst, h⟩
    rw [show color t = _ from dite_eq_left ht]
    intro equal
    by_cases hs : earlier s
    · let a := Classical.choose hs
      let b := Classical.choose ht
      have ha : Before a.val s.val ∧ H.coe.Adj a s := Classical.choose_spec hs
      have hb : Before b.val t.val ∧ H.coe.Adj b t := Classical.choose_spec ht
      have hcolorS :
          color s = s.val.values ⟨a.val.level, ha.1.1⟩ + 1 := dite_eq_left hs
      rw [hcolorS] at equal
      have hlt := ha.1.1.trans hst.1
      have hvalues : t.val.values ⟨a.val.level, hlt⟩ = t.val.values ⟨b.val.level, hb.1.1⟩ := by
        have hp := hst.2 ⟨a.val.level, ha.1.1⟩
        exact hp.symm.trans (Nat.add_right_cancel equal)
      have hlevels := congrArg Subtype.val (t.val.values.injective hvalues)
      have hab : a = b := Subtype.ext (eq_of_predecessors (before_trans ha.1 hst) hb.1 hlevels)
      have htriangle : H.coe.IsNClique 3 {a, s, t} :=
        SimpleGraph.is3Clique_triple_iff.mpr ⟨ha.2, hab.symm ▸ hb.2, h⟩
      obtain ⟨v, w, hw, hthree⟩ :=
        SimpleGraph.is3Clique_iff_exists_cycle_length_three.mp ⟨_, htriangle⟩
      exact (Nat.lt_irrefl 3) (hthree ▸ hnotri v w hw (hthree.symm ▸ by decide))
    · rw [show color s = 0 from dite_eq_right hs] at equal
      omega
  refine ⟨SimpleGraph.Coloring.mk color (fun {s t} h => ?_)⟩
  rcases H.coe_adj_sub s t h with hst | hts
  · exact valid h hst
  · exact (valid h.symm hts).symm

end PrefixGraph
