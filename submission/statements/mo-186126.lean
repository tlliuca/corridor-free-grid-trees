import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Counting and sampling grid spanning trees without corridors

Frédéric Chapoton asks for counting and random-generation methods for spanning
trees of a grid with no vertex having exactly two neighbors on opposite sides.
Source: https://mathoverflow.net/questions/186126
Formalization and solution credit: @tlliuca.

Rows and columns count grid vertices (the cells of a rectangular board).
The algorithm calls an ordinary spanning-tree counter on edge-deleted grids.
It excludes each possible straight corridor by inclusion–exclusion. The sampler
uses the resulting counts of completions to decode a uniformly chosen rank.
-/

namespace OMA.S_mo_186126

namespace CorridorCount

variable {E : Type*} [DecidableEq E]

def fits (T : Finset E) (required deleted : List E) : Prop :=
  (∀ e ∈ required, e ∈ T) ∧ (∀ e ∈ deleted, e ∉ T)

/-- Enforce required edges by differencing ordinary deletion counts. -/
def force (oracle : List E → ℤ) : List E → List E → ℤ
  | [], deleted => oracle deleted
  | e :: required, deleted =>
    force oracle required deleted - force oracle required (e :: deleted)

/-- Subtract trees realizing each pair of required and forbidden edges. -/
def avoid (oracle : List E → ℤ) : List (List E × List E) → List E → List E → ℤ
  | [], required, deleted => force oracle required deleted
  | b :: rest, required, deleted =>
    avoid oracle rest required deleted -
      avoid oracle rest (b.1 ++ required) (b.2 ++ deleted)

end CorridorCount

namespace CorridorGrid

open scoped Classical

open CorridorCount

abbrev Cell (rows cols : ℕ) := Fin rows × Fin cols

abbrev Edge (rows cols : ℕ) := Sym2 (Cell rows cols)

variable {r c : ℕ}

def unitStep (x y : ℕ) : Prop := x + 1 = y ∨ y + 1 = x

/-- Two cells are adjacent exactly when they share a side. -/
def grid (r c : ℕ) : SimpleGraph (Cell r c) where
  Adj x y := (x.1 = y.1 ∧ unitStep x.2.val y.2.val) ∨
    (x.2 = y.2 ∧ unitStep x.1.val y.1.val)
  symm.symm x y h := by
    rcases h with ⟨h, h₁ | h₂⟩ | ⟨h, h₁ | h₂⟩
    · exact Or.inl ⟨h.symm, Or.inr h₁⟩
    · exact Or.inl ⟨h.symm, Or.inl h₂⟩
    · exact Or.inr ⟨h.symm, Or.inr h₁⟩
    · exact Or.inr ⟨h.symm, Or.inl h₂⟩
  loopless.irrefl x := by simp [unitStep]

noncomputable def gridEdges (r c : ℕ) : Finset (Edge r c) :=
  (grid r c).edgeFinset

def edgeGraph (T : Finset (Edge r c)) : SimpleGraph (Cell r c) :=
  SimpleGraph.fromEdgeSet (T : Set (Edge r c))

/-- The edge sets of spanning trees on all grid vertices. -/
noncomputable def trees (r c : ℕ) : Finset (Finset (Edge r c)) :=
  (gridEdges r c).powerset.filter fun T => (edgeGraph T).IsTree

/-- The smaller coordinate comes first to list each opposite pair once. -/
def opposite (v a b : Cell r c) : Prop :=
  (grid r c).Adj v a ∧ (grid r c).Adj v b ∧
    ((a.1 = b.1 ∧ a.2 < b.2) ∨ (a.2 = b.2 ∧ a.1 < b.1))

def hasCorridor (T : Finset (Edge r c)) : Prop :=
  ∃ v a b : Cell r c, opposite v a b ∧
    ∀ w, (edgeGraph T).Adj v w ↔ w = a ∨ w = b

noncomputable def corridorFreeTrees (r c : ℕ) : Finset (Finset (Edge r c)) :=
  (trees r c).filter fun T => ¬hasCorridor T

/-- Require the two opposite edges and forbid all other incident edges. -/
noncomputable def pattern (v a b : Cell r c) : List (Edge r c) × List (Edge r c) :=
  ([s(v, a), s(v, b)],
   ((Finset.univ.filter fun w => (grid r c).Adj v w ∧ w ≠ a ∧ w ≠ b).toList.map
     fun w => s(v, w)))

noncomputable def patterns (r c : ℕ) : List (List (Edge r c) × List (Edge r c)) :=
  ((Finset.univ : Finset (Cell r c × Cell r c × Cell r c)).filter
    fun t => opposite t.1 t.2.1 t.2.2).toList.map fun t => pattern t.1 t.2.1 t.2.2

/-- Ordinary spanning-tree count after deleting a list of grid edges. -/
noncomputable def ordinaryTreeCount (r c : ℕ) (deleted : List (Edge r c)) : ℤ :=
  ((((gridEdges r c \ deleted.toFinset).powerset.filter
    fun T => (edgeGraph T).IsTree).card) : ℤ)

noncomputable def corridorCount (r c : ℕ) (required deleted : List (Edge r c)) : ℤ :=
  avoid (ordinaryTreeCount r c) (patterns r c) required deleted

end CorridorGrid

namespace CorridorSampling

variable {E : Type*} [DecidableEq E]

/-- Omitted edges precede included edges in the rank order. -/
def decode (ways : List E → List E → ℕ) : List E → List E → List E → ℕ → Finset E
  | [], r, _, _ => r.toFinset
  | e :: es, r, d, i =>
    if i < ways r (e :: d) then decode ways es r (e :: d) i
    else decode ways es (e :: r) d (i - ways r (e :: d))

end CorridorSampling

open scoped Classical

open CorridorCount CorridorGrid CorridorSampling

/-- The integer recurrence counts every constrained family of corridor-free spanning trees.
For the unconstrained family, decoding ranks gives a bijection, hence an exact uniform sampler. -/
theorem main : ∀ r c : ℕ,
    (∀ required deleted : List (Edge r c),
      corridorCount r c required deleted =
        (((corridorFreeTrees r c).filter (fun T => fits T required deleted)).card : ℤ)) ∧
    (∃ b : Fin (corridorFreeTrees r c).card ≃ ↥(corridorFreeTrees r c),
      ∀ i, (b i).val =
        decode (fun required deleted => (corridorCount r c required deleted).toNat)
          (gridEdges r c).toList [] [] i.val) := by
  sorry

end OMA.S_mo_186126
