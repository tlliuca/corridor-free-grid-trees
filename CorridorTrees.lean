import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Tauto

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

namespace CorridorCount

variable {E : Type*} [DecidableEq E]

def allowed (T : Finset E) (patterns : List (List E × List E)) : Prop :=
  ∀ b ∈ patterns, ¬fits T b.1 b.2

noncomputable def count (F : Finset (Finset E)) (p : Finset E → Prop) : ℤ := by
  classical
  exact ∑ T ∈ F, if p T then 1 else 0

theorem count_eq_card_filter {α : Type*} (F : Finset (Finset α)) (p : Finset α → Prop) [DecidablePred p] :
    count F p = ((F.filter p).card : ℤ) := by
  classical
  unfold count
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases h : p T <;> simp [h]

theorem force_correct (F : Finset (Finset E)) (required deleted : List E) :
    force (fun d => count F (fun T => fits T [] d)) required deleted =
      count F (fun T => fits T required deleted) := by
  classical
  induction required generalizing deleted with
  | nil => rfl
  | cons e rest ih =>
    rw [force, ih, ih]
    unfold count
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hdel : fits T rest (e :: deleted) ↔ fits T rest deleted ∧ e ∉ T := by
      simp [fits, and_left_comm, and_comm]
    have hreq : fits T (e :: rest) deleted ↔ fits T rest deleted ∧ e ∈ T := by
      simp [fits, and_assoc, and_comm]
    by_cases h : fits T rest deleted <;> by_cases he : e ∈ T <;> simp [hdel, hreq, h, he]

theorem avoid_correct (F : Finset (Finset E)) (patterns : List (List E × List E))
    (required deleted : List E) :
    avoid (fun d => count F (fun T => fits T [] d)) patterns required deleted =
      count F (fun T => allowed T patterns ∧ fits T required deleted) := by
  classical
  induction patterns generalizing required deleted with
  | nil => simp [avoid, force_correct, allowed]
  | cons b rest ih =>
    rw [avoid, ih, ih]
    unfold count
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hjoin : fits T (b.1 ++ required) (b.2 ++ deleted) ↔
        fits T required deleted ∧ fits T b.1 b.2 := by
      simp [fits, List.mem_append, or_imp, forall_and, and_assoc, and_left_comm, and_comm]
    have hcons : allowed T (b :: rest) ↔ ¬fits T b.1 b.2 ∧ allowed T rest := by
      simp [allowed]
    by_cases ha : allowed T rest <;> by_cases hr : fits T required deleted <;>
      by_cases hb : fits T b.1 b.2 <;> simp [hjoin, hcons, ha, hr, hb]

theorem avoid_eq_card (F : Finset (Finset E)) (patterns : List (List E × List E))
    (required deleted : List E)
    [DecidablePred (fun T => allowed T patterns ∧ fits T required deleted)] :
    avoid (fun d => count F (fun T => fits T [] d)) patterns required deleted =
      ((F.filter (fun T => allowed T patterns ∧ fits T required deleted)).card : ℤ) := by
  rw [avoid_correct, count_eq_card_filter]

end CorridorCount

namespace CorridorGrid

open scoped Classical

open CorridorCount

variable {r c : ℕ}

theorem grid_adj_of_mem {T : Finset (Edge r c)} (hT : T ⊆ gridEdges r c)
    {v w : Cell r c} (h : s(v, w) ∈ T) : (grid r c).Adj v w := by
  exact SimpleGraph.mem_edgeFinset.mp (hT h)

theorem edgeGraph_adj_iff {T : Finset (Edge r c)} (hT : T ⊆ gridEdges r c)
    (v w : Cell r c) : (edgeGraph T).Adj v w ↔ s(v, w) ∈ T := by
  change (s(v, w) ∈ T ∧ v ≠ w) ↔ _
  exact ⟨And.left, fun h => ⟨h, (grid_adj_of_mem hT h).ne⟩⟩

theorem matches_pattern_iff {T : Finset (Edge r c)} (hT : T ⊆ gridEdges r c)
    (v a b : Cell r c) :
    fits T (pattern v a b).1 (pattern v a b).2 ↔
      ∀ w, (edgeGraph T).Adj v w ↔ w = a ∨ w = b := by
  simp only [edgeGraph_adj_iff hT]
  constructor
  · rintro ⟨inc, exc⟩ w
    constructor
    · intro hw
      by_contra! h
      apply exc s(v, w) _ hw
      exact List.mem_map.mpr ⟨w, by simpa [pattern] using
        (show (grid r c).Adj v w ∧ w ≠ a ∧ w ≠ b from ⟨grid_adj_of_mem hT hw, h⟩), rfl⟩
    · rintro (rfl | rfl) <;> apply inc <;> simp [pattern]
  · intro hn
    constructor
    · intro e he
      simp only [pattern, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (hn a).2 (Or.inl rfl)
      · exact (hn b).2 (Or.inr rfl)
    · intro e he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he
      have h : (grid r c).Adj v w ∧ w ≠ a ∧ w ≠ b := by simpa using hw
      exact fun hin => ((hn w).1 hin).elim h.2.1 h.2.2

theorem allowed_iff {T : Finset (Edge r c)} (hT : T ⊆ gridEdges r c) :
    allowed T (patterns r c) ↔ ¬hasCorridor T := by
  constructor
  · rintro ha ⟨v, a, b, hop, hn⟩
    apply ha (pattern v a b) _ ((matches_pattern_iff hT v a b).2 hn)
    exact List.mem_map.mpr ⟨(v, a, b), by simpa using hop, rfl⟩
  · intro hn p hp hm
    obtain ⟨⟨v, a, b⟩, h, rfl⟩ := List.mem_map.mp hp
    exact hn ⟨v, a, b, by simpa using h, (matches_pattern_iff hT v a b).1 hm⟩

noncomputable def deletionCount (r c : ℕ) (deleted : List (Edge r c)) : ℤ :=
  count (trees r c) (fun T => fits T [] deleted)

theorem deletionCount_eq_card (r c : ℕ) (deleted : List (Edge r c)) :
    deletionCount r c deleted =
      ((((gridEdges r c \ deleted.toFinset).powerset.filter
        fun T => (edgeGraph T).IsTree).card) : ℤ) := by
  rw [deletionCount, count_eq_card_filter]
  congr 1
  apply congrArg Finset.card
  ext T
  simp only [trees, Finset.mem_filter, Finset.mem_powerset, fits, List.not_mem_nil,
    false_implies, implies_true, true_and]
  constructor
  · rintro ⟨⟨hsub, htree⟩, hd⟩
    exact ⟨fun e he => Finset.mem_sdiff.mpr
      ⟨hsub he, fun h => hd e (List.mem_toFinset.mp h) he⟩, htree⟩
  · rintro ⟨hsub, htree⟩
    exact ⟨⟨fun e he => (Finset.mem_sdiff.mp (hsub he)).1, htree⟩,
      fun e hd he => (Finset.mem_sdiff.mp (hsub he)).2 (List.mem_toFinset.mpr hd)⟩

theorem subset_gridEdges_of_mem {T : Finset (Edge r c)} (h : T ∈ corridorFreeTrees r c) :
    T ⊆ gridEdges r c :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1

theorem count_completions (r c : ℕ) (required deleted : List (Edge r c)) :
    avoid (deletionCount r c) (patterns r c) required deleted =
      (((corridorFreeTrees r c).filter (fun T => fits T required deleted)).card : ℤ) := by
  change avoid (fun d => count (trees r c) (fun T => fits T [] d)) _ _ _ = _
  rw [avoid_eq_card]
  congr 1
  apply congrArg Finset.card
  ext T
  simp only [corridorFreeTrees, Finset.mem_filter]
  by_cases ht : T ∈ trees r c
  · have hsub : T ⊆ gridEdges r c := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
    simp [ht, allowed_iff hsub]
  · simp [ht]

end CorridorGrid

namespace CorridorSampling

variable {E : Type*} [DecidableEq E]

noncomputable def completions (F : Finset (Finset E)) (r d : List E) : Finset (Finset E) := by
  classical
  exact F.filter fun T => (∀ e ∈ r, e ∈ T) ∧ (∀ e ∈ d, e ∉ T)

def encode (ways : List E → List E → ℕ) (T : Finset E) : List E → List E → List E → ℕ
  | [], _, _ => 0
  | e :: es, r, d =>
    if e ∈ T then ways r (e :: d) + encode ways T es (e :: r) d
    else encode ways T es r (e :: d)

theorem completions_take (F : Finset (Finset E)) (r d : List E) (e : E) :
    completions F (e :: r) d = (completions F r d).filter (fun T => e ∈ T) := by
  classical
  ext T
  simp [completions]
  aesop

theorem completions_drop (F : Finset (Finset E)) (r d : List E) (e : E) :
    completions F r (e :: d) = (completions F r d).filter (fun T => e ∉ T) := by
  classical
  ext T
  simp [completions]
  aesop

theorem encode_correct (F : Finset (Finset E)) (ways : List E → List E → ℕ)
    (hw : ∀ r d, ways r d = (completions F r d).card)
    (es r d : List E) (T : Finset E) (ht : T ∈ completions F r d)
    (hc : ∀ x ∈ T, x ∈ r ∨ x ∈ es) :
    encode ways T es r d < ways r d ∧ decode ways es r d (encode ways T es r d) = T := by
  classical
  induction es generalizing r d with
  | nil =>
    have hr : ∀ x ∈ r, x ∈ T := ((Finset.mem_filter.mp ht).2).1
    refine ⟨?_, ?_⟩
    · simpa [encode, hw] using Finset.card_pos.mpr ⟨T, ht⟩
    · ext x
      simpa only [encode, decode, List.mem_toFinset] using
        (show x ∈ r ↔ x ∈ T from ⟨hr x, fun h => by simpa using hc x h⟩)
  | cons e es ih =>
    have hsplit : ways (e :: r) d + ways r (e :: d) = ways r d := by
      simp only [hw, completions_take, completions_drop]
      exact Finset.card_filter_add_card_filter_not (fun T : Finset E => e ∈ T)
    by_cases he : e ∈ T
    · have ht' : T ∈ completions F (e :: r) d := by
        rw [completions_take]
        exact Finset.mem_filter.mpr ⟨ht, he⟩
      have hc' : ∀ x ∈ T, x ∈ e :: r ∨ x ∈ es := by
        intro x hx
        have h := hc x hx
        simp only [List.mem_cons] at *
        tauto
      obtain ⟨hbound, hdecode⟩ := ih (e :: r) d ht' hc'
      simp only [encode, if_pos he]
      refine ⟨by omega, ?_⟩
      have hskip : ¬ ways r (e :: d) + encode ways T es (e :: r) d < ways r (e :: d) := by omega
      simpa [decode, hskip] using hdecode
    · have ht' : T ∈ completions F r (e :: d) := by
        rw [completions_drop]
        exact Finset.mem_filter.mpr ⟨ht, he⟩
      have hc' : ∀ x ∈ T, x ∈ r ∨ x ∈ es := by
        intro x hx
        have h := hc x hx
        simp only [List.mem_cons] at h
        rcases h with h | h | h
        · exact Or.inl h
        · exact False.elim (he (h ▸ hx))
        · exact Or.inr h
      obtain ⟨hbound, hdecode⟩ := ih r (e :: d) ht' hc'
      simp only [encode, if_neg he]
      exact ⟨by omega, by simpa [decode, hbound] using hdecode⟩

theorem decode_equiv (F : Finset (Finset E)) (ways : List E → List E → ℕ)
    (hw : ∀ r d, ways r d = (completions F r d).card)
    (edges : List E) (cover : ∀ T ∈ F, ∀ x ∈ T, x ∈ edges) :
    ∃ b : Fin F.card ≃ ↥F, ∀ i, (b i).val = decode ways edges [] [] i.val := by
  classical
  have he : completions F [] [] = F := by ext T; simp [completions]
  have hw0 : ways [] [] = F.card := by rw [hw, he]
  have hc (T : ↥F) := encode_correct F ways hw edges [] [] T.val
    (by rw [he]; exact T.property) (by simpa using cover T.val T.property)
  let f (T : ↥F) : Fin F.card := ⟨encode ways T.val edges [] [], by
    simpa only [← hw0] using (hc T).1⟩
  have hinj : Function.Injective f := by
    intro A B h
    have h' := congrArg (fun i : Fin F.card => decode ways edges [] [] i.val) h
    change decode ways edges [] [] (encode ways A.val edges [] []) =
      decode ways edges [] [] (encode ways B.val edges [] []) at h'
    exact Subtype.ext ((hc A).2.symm.trans (h'.trans (hc B).2))
  let equiv : ↥F ≃ Fin F.card := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩)
  refine ⟨equiv.symm, fun i => ?_⟩
  have h := congrArg Fin.val (equiv.apply_symm_apply i)
  change encode ways (equiv.symm i).val edges [] [] = i.val at h
  exact (hc (equiv.symm i)).2.symm.trans (congrArg (decode ways edges [] []) h)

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
  intro r c
  have horacle : ordinaryTreeCount r c = deletionCount r c :=
    funext fun d => (deletionCount_eq_card r c d).symm
  have hcount (required deleted : List (Edge r c)) :
      corridorCount r c required deleted =
        (((corridorFreeTrees r c).filter (fun T => fits T required deleted)).card : ℤ) := by
    simpa only [corridorCount, horacle] using count_completions r c required deleted
  refine ⟨hcount, decode_equiv (corridorFreeTrees r c) _ ?_ (gridEdges r c).toList ?_⟩
  · intro required deleted
    rw [hcount]
    simp only [Int.toNat_natCast]
    apply congrArg Finset.card
    unfold completions fits
    congr 1
  · intro T hT e he
    exact Finset.mem_toList.mpr (subset_gridEdges_of_mem hT he)

end OMA.S_mo_186126
