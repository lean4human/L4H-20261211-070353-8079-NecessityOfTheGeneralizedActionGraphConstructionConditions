import Mathlib

abbrev ActionGraphVertex (s : ℕ → ℕ) := Σ label : ℕ, Fin (s label)

abbrev ActionGraphStage (s : ℕ → ℕ) (n : ℕ) :=
  {v : ActionGraphVertex s // v.1 ≤ n}

def actionGraphStageEdge {s : ℕ → ℕ} {n : ℕ}
    (edge : ActionGraphVertex s → ActionGraphVertex s → Prop)
    (v w : ActionGraphStage s n) : Prop :=
  edge v.val w.val

abbrev ActionGraphSubtree {s : ℕ → ℕ} {n : ℕ}
    (edge : ActionGraphVertex s → ActionGraphVertex s → Prop)
    (v : ActionGraphStage s n) :=
  {w : ActionGraphStage s n // Relation.ReflTransGen (actionGraphStageEdge edge) v w}

def actionGraphSubtreeIso {s : ℕ → ℕ} {n : ℕ}
    (edge : ActionGraphVertex s → ActionGraphVertex s → Prop)
    (v : ActionGraphStage s n) (k : ℕ) : Prop :=
  ∃ equiv : ActionGraphStage s k ≃ ActionGraphSubtree edge v,
    (∀ u : ActionGraphStage s k, u.val.1 = 0 → (equiv u).val = v) ∧
    (∀ u w : ActionGraphStage s k,
      actionGraphStageEdge edge u w ↔
        actionGraphStageEdge edge (equiv u).val (equiv w).val) ∧
    (∀ u : ActionGraphStage s k, (equiv u).val.val.1 = u.val.1 + v.val.1)

def actionGraphsRealize (s : ℕ → ℕ) : Prop :=
  ∃ edge : ActionGraphVertex s → ActionGraphVertex s → Prop,
    (∀ v w : ActionGraphVertex s, edge v w → v.1 < w.1) ∧
    (∀ w : ActionGraphVertex s, 0 < w.1 → ∃! v : ActionGraphVertex s, edge v w) ∧
    (∀ (n : ℕ) (v : ActionGraphStage s n),
      ∃ k : ℕ, k ≤ n ∧ actionGraphSubtreeIso edge v k) ∧
    (∀ (n : ℕ) (v : ActionGraphStage s n),
      (∀ w : ActionGraphStage s n, ¬ actionGraphStageEdge edge v w) → v.val.1 = n)

def actionGraphPositiveDecomposition (s : ℕ → ℕ) : Prop :=
  ∃ z : ℕ → ℕ,
    (∀ i : ℕ, 1 ≤ i → 0 < z i) ∧
    z 1 = s 1 ∧
    (∀ n : ℕ, 2 ≤ n →
      s n = z n + Finset.sum (Finset.Icc 1 (n - 1)) (fun i => z i * s (n - i)))

def wishpool_target_prop : Prop :=
  ∀ s : ℕ → ℕ, (∀ n : ℕ, 0 < s n) → actionGraphsRealize s →
    s 0 = 1 ∧ actionGraphPositiveDecomposition s
