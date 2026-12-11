-- trureturing-ref: 0f32282effa807a75103fd2a4049cebab2bf2f71
import Target
import D5.S3.Combinatorics.Graph.ActionGraphs.PositiveNecessity

open Relation

-- Reuse the finite path witness inside the pinned negation theorem.
open private D5.S3.Combinatorics.Graph.ActionGraphs.PositiveNecessity.path_family_legal
  from D5.S3.Combinatorics.Graph.ActionGraphs.PositiveNecessity

private theorem constantOne_label_injective :
    Function.Injective (fun v : ActionGraphVertex (fun _ => 1) => v.1) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  change i = j at h
  subst j
  cases Subsingleton.elim a b
  rfl

private def constantOneStageEquiv (n : ℕ) :
    ActionGraphStage (fun _ => 1) n ≃ Fin (n + 1) where
  toFun v := ⟨v.val.1, Nat.lt_succ_of_le v.property⟩
  invFun i := ⟨⟨i.val, 0⟩, Nat.le_of_lt_succ i.isLt⟩
  left_inv v := Subtype.ext (constantOne_label_injective rfl)
  right_inv i := Fin.ext rfl

private def constantOneEdge
    (v w : ActionGraphVertex (fun _ => 1)) : Prop :=
  v.1 ⋖ w.1

private theorem constantOneStageEquiv_edge {n : ℕ}
    (v w : ActionGraphStage (fun _ => 1) n) :
    actionGraphStageEdge constantOneEdge v w ↔
      constantOneStageEquiv n v ⋖ constantOneStageEquiv n w := by
  simp [actionGraphStageEdge, constantOneEdge, constantOneStageEquiv,
    Fin.covBy_iff, Nat.covBy_iff_add_one_eq]

private theorem mapPathReachability {α β : Type} {r : α → α → Prop}
    {q : β → β → Prop} (f : α → β)
    (mapEdge : ∀ a b, r a b → q (f a) (f b))
    {a b : α} (h : ReflTransGen r a b) : ReflTransGen q (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail (mapEdge _ _ edge)

/-- Change coordinates on the induced descendants of a vertex of the archived path. -/
private def constantOneSubtreeEquiv {n : ℕ}
    (v : ActionGraphStage (fun _ => 1) n) :
    ActionGraphSubtree constantOneEdge v ≃
      {w : Fin (n + 1) // ReflTransGen CovBy (constantOneStageEquiv n v) w} where
  toFun w := ⟨constantOneStageEquiv n w.val,
    mapPathReachability (constantOneStageEquiv n)
      (fun a b => (constantOneStageEquiv_edge a b).mp) w.property⟩
  invFun w := ⟨(constantOneStageEquiv n).symm w.val, by
    have h := mapPathReachability (constantOneStageEquiv n).symm
      (r := CovBy) (q := actionGraphStageEdge constantOneEdge) (fun a b hab => by
        apply (constantOneStageEquiv_edge _ _).mpr
        simpa only [Equiv.apply_symm_apply] using hab) w.property
    simpa only [Equiv.symm_apply_apply] using h⟩
  left_inv w := Subtype.ext ((constantOneStageEquiv n).symm_apply_apply w.val)
  right_inv w := Subtype.ext ((constantOneStageEquiv n).apply_symm_apply w.val)

private theorem constantOne_realizes : actionGraphsRealize (fun _ => 1) := by
  have hpath :
      D5.S3.Combinatorics.Graph.ActionGraphs.PositiveNecessity.IsGeneralizedActionGraph
        (fun _ => 1) (fun n => Fin (n + 1)) (fun _ => ⟨CovBy⟩) (fun _ => 0)
        (fun _ => Fin.val) (fun _ => Fin.castSuccEmb) := by
    first
    | exact D5.S3.Combinatorics.Graph.ActionGraphs.PositiveNecessity.path_family_legal
    | exact path_family_legal
  rcases hpath with ⟨_, _, subtrees, leaves⟩
  refine ⟨constantOneEdge, ?_, ?_, ?_, ?_⟩
  · intro v w h
    change v.1 ⋖ w.1 at h
    exact h.lt
  · intro w hw
    let parent : ActionGraphVertex (fun _ => 1) := ⟨w.1 - 1, 0⟩
    refine ⟨parent, ?_, ?_⟩
    · change parent.1 ⋖ w.1
      rw [Nat.covBy_iff_add_one_eq]
      change w.1 - 1 + 1 = w.1
      omega
    · intro v hv
      change v.1 ⋖ w.1 at hv
      rw [Nat.covBy_iff_add_one_eq] at hv
      apply constantOne_label_injective
      change v.1 = w.1 - 1
      omega
  · intro n v
    rcases subtrees n (constantOneStageEquiv n v) with ⟨k, hk, e, root, shift, labels⟩
    have offset : shift = v.val.1 := by
      have h := labels (0 : Fin (k + 1))
      rw [root] at h
      change v.val.1 = 0 + shift at h
      simpa only [Nat.zero_add] using h.symm
    refine ⟨k, hk, ((constantOneStageEquiv k).trans e.toEquiv).trans
      (constantOneSubtreeEquiv v).symm, ?_, ?_, ?_⟩
    · intro u hu
      have hu' : constantOneStageEquiv k u = 0 := Fin.ext hu
      change (constantOneStageEquiv n).symm (e (constantOneStageEquiv k u)).val = v
      simp only [hu', root, Equiv.symm_apply_apply]
    · intro u w
      change actionGraphStageEdge constantOneEdge u w ↔
        actionGraphStageEdge constantOneEdge
          ((constantOneStageEquiv n).symm (e (constantOneStageEquiv k u)).val)
          ((constantOneStageEquiv n).symm (e (constantOneStageEquiv k w)).val)
      simp only [constantOneStageEquiv_edge, Equiv.apply_symm_apply]
      exact e.map_rel_iff'.symm
    · intro u
      change (e (constantOneStageEquiv k u)).val.val = u.val.1 + v.val.1
      rw [← offset]
      exact labels (constantOneStageEquiv k u)
  · intro n v noChild
    apply leaves n (constantOneStageEquiv n v)
    intro w hw
    change constantOneStageEquiv n v ⋖ w at hw
    apply noChild ((constantOneStageEquiv n).symm w)
    apply (constantOneStageEquiv_edge _ _).mpr
    simpa only [Equiv.apply_symm_apply] using hw

/-- The archived directed paths force the second coefficient to be zero. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨_, z, hz, hfirst, hrec⟩ := h (fun _ => 1) (by simp) constantOne_realizes
  have hsecond := hrec 2 (by decide)
  have hpositive := hz 2 (by decide)
  change z 1 = 1 at hfirst
  change 1 = z 2 + Finset.sum (Finset.Icc 1 1) (fun i => z i * 1) at hsecond
  rw [Finset.Icc_self, Finset.sum_singleton, mul_one] at hsecond
  omega
