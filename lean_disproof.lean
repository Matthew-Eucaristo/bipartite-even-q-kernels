import OMAStatements.S_arxiv_2608_00825

/-!
# Disproof of the even-$q$ bipartite small $q$-kernel bound (arXiv:2608.00825)

Credit: @Matthew-Eucaristo

We disprove `OMA.S_arxiv_2608_00825.main` by constructing, for every integer `s ≥ 1`,
the explicit strongly connected bipartite digraph `B2 s` on `8 * s + 2` vertices whose
every `2`-kernel `Q` satisfies `|Q| ≥ 3 * s`. For any candidate constant `C : ℕ`, choosing
`s = 3 * C + 3` gives `3 * |Q| ≥ 9 * s > (8 * s + 2) + 3 * C`.
-/

namespace OMA.P_arxiv_2608_00825

open OMA.S_arxiv_2608_00825

private def adjB2 (s : ℕ) (u v : Fin (8 * s + 2)) : Prop :=
  (u.val < 6 * s ∧ v.val = (u.val + 1) % (6 * s)) ∨
  (u.val < 6 * s ∧ u.val % 2 = 1 ∧ v.val = 6 * s) ∨
  (u.val = 6 * s ∧ ∃ j : ℕ, j < s ∧ v.val = 6 * s + 2 + 2 * j) ∨
  (∃ j : ℕ, j < s ∧ u.val = 6 * s + 2 + 2 * j ∧ v.val = 6 * s + 2 + 2 * j + 1) ∨
  (∃ j : ℕ, j < s ∧ u.val = 6 * s + 2 + 2 * j + 1 ∧ v.val = 6 * s + 1) ∨
  (u.val = 6 * s + 1 ∧ v.val = 0)

def B2 (s : ℕ) (_hs : 1 ≤ s) : OMA.S_arxiv_2608_00825.Digraph (Fin (8 * s + 2)) where
  adj := adjB2 s
  loopless := by
    intro v h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, j, _, h2⟩ | ⟨j, _, h1, h2⟩ | ⟨j, _, h1, h2⟩ | ⟨h1, h2⟩
    · have : (v.val + 1) % (6 * s) ≠ v.val := by
        by_cases hv : v.val + 1 < 6 * s
        · rw [Nat.mod_eq_of_lt hv]; omega
        · have : v.val + 1 = 6 * s := by omega
          rw [this, Nat.mod_self]; omega
      exact this h2.symm
    · omega
    · omega
    · omega
    · omega
    · omega

private lemma reachable_mono {V : Type*} {D : OMA.S_arxiv_2608_00825.Digraph V} {k1 k2 : ℕ} {u v : V}
    (h : ReachableWithin D k1 u v) (hle : k1 ≤ k2) : ReachableWithin D k2 u v := by
  induction h generalizing k2 with
  | refl v _ => exact ReachableWithin.refl v k2
  | step ha hr ih =>
    cases k2 with
    | zero => omega
    | succ m => exact ReachableWithin.step ha (ih (by omega))

private lemma reachable_trans {V : Type*} {D : OMA.S_arxiv_2608_00825.Digraph V} {k1 k2 : ℕ} {u v w : V}
    (h1 : ReachableWithin D k1 u v) (h2 : ReachableWithin D k2 v w) :
    ReachableWithin D (k1 + k2) u w := by
  induction h1 with
  | refl v k => exact reachable_mono h2 (by omega)
  | step ha hr ih =>
    have := ReachableWithin.step ha (ih h2)
    simpa [Nat.succ_add] using this

private lemma c0_reaches_cycle (s : ℕ) (hs : 1 ≤ s) (i : ℕ) (hi : i < 6 * s) :
    ReachableWithin (B2 s hs) i ⟨0, by omega⟩ ⟨i, by omega⟩ := by
  induction i with
  | zero => exact ReachableWithin.refl _ 0
  | succ m ih =>
    have hm : m < 6 * s := by omega
    have hstep : (B2 s hs).adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
      left
      refine ⟨hm, ?_⟩
      simp [Nat.mod_eq_of_lt hi]
    have h1 : ReachableWithin (B2 s hs) 1 ⟨m, by omega⟩ ⟨m + 1, by omega⟩ :=
      ReachableWithin.step hstep (ReachableWithin.refl _ 0)
    exact reachable_trans (ih hm) h1

private lemma cycle_reaches_c0 (s : ℕ) (hs : 1 ≤ s) (d : ℕ) (hd : d ≤ 6 * s) :
    ∀ (i : ℕ) (hi : i < 6 * s), 6 * s - i = d →
      ReachableWithin (B2 s hs) d ⟨i, by omega⟩ ⟨0, by omega⟩ := by
  induction d with
  | zero =>
    intro i hi h0
    omega
  | succ m ih =>
    intro i hi hm
    by_cases hlast : i + 1 = 6 * s
    · have hstep : (B2 s hs).adj ⟨i, by omega⟩ ⟨0, by omega⟩ := by
        left
        refine ⟨hi, ?_⟩
        simp [hlast]
      exact ReachableWithin.step hstep (ReachableWithin.refl _ m)
    · have hi1 : i + 1 < 6 * s := by omega
      have hstep : (B2 s hs).adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
        left
        refine ⟨hi, ?_⟩
        simp [Nat.mod_eq_of_lt hi1]
      exact ReachableWithin.step hstep (ih (by omega) (i + 1) hi1 (by omega))

lemma B2_stronglyConnected (s : ℕ) (hs : 1 ≤ s) : StronglyConnected (B2 s hs) := by
  have c0_to_w : ReachableWithin (B2 s hs) 2 ⟨0, by omega⟩ ⟨6 * s, by omega⟩ := by
    have h01 : (B2 s hs).adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      left; refine ⟨by dsimp; omega, ?_⟩; simp [Nat.mod_eq_of_lt (show 1 < 6 * s by omega)]
    have h1w : (B2 s hs).adj ⟨1, by omega⟩ ⟨6 * s, by omega⟩ := by
      right; left
      refine ⟨?_, ?_, rfl⟩
      · change 1 < 6 * s; omega
      · change 1 % 2 = 1; norm_num
    exact ReachableWithin.step h01 (ReachableWithin.step h1w (ReachableWithin.refl _ 0))
  have w_to_y1 : ∀ j : ℕ, (hj : j < s) →
      (B2 s hs).adj ⟨6 * s, by omega⟩ ⟨6 * s + 2 + 2 * j, by omega⟩ := by
    intro j hj; right; right; left; exact ⟨rfl, j, hj, rfl⟩
  have y1_to_y2 : ∀ j : ℕ, (hj : j < s) →
      (B2 s hs).adj ⟨6 * s + 2 + 2 * j, by omega⟩ ⟨6 * s + 2 + 2 * j + 1, by omega⟩ := by
    intro j hj; right; right; right; left; exact ⟨j, hj, rfl, rfl⟩
  have y2_to_z : ∀ j : ℕ, (hj : j < s) →
      (B2 s hs).adj ⟨6 * s + 2 + 2 * j + 1, by omega⟩ ⟨6 * s + 1, by omega⟩ := by
    intro j hj; right; right; right; right; left; exact ⟨j, hj, rfl, rfl⟩
  have z_to_c0 : (B2 s hs).adj ⟨6 * s + 1, by omega⟩ ⟨0, by omega⟩ := by
    right; right; right; right; right; exact ⟨rfl, rfl⟩
  have to_c0 : ∀ u : Fin (8 * s + 2), ∃ k, ReachableWithin (B2 s hs) k u ⟨0, by omega⟩ := by
    intro u
    by_cases h1 : u.val < 6 * s
    · refine ⟨6 * s - u.val, ?_⟩
      simpa using cycle_reaches_c0 s hs (6 * s - u.val) (by omega) u.val h1 rfl
    · by_cases h2 : u.val = 6 * s
      · refine ⟨4, ?_⟩
        have hu : u = ⟨6 * s, by omega⟩ := Fin.ext h2
        rw [hu]
        exact ReachableWithin.step (w_to_y1 0 (by omega))
          (ReachableWithin.step (y1_to_y2 0 (by omega))
            (ReachableWithin.step (y2_to_z 0 (by omega))
              (ReachableWithin.step z_to_c0 (ReachableWithin.refl _ 0))))
      · by_cases h3 : u.val = 6 * s + 1
        · refine ⟨1, ?_⟩
          have hu : u = ⟨6 * s + 1, by omega⟩ := Fin.ext h3
          rw [hu]
          exact ReachableWithin.step z_to_c0 (ReachableWithin.refl _ 0)
        · set t := u.val - (6 * s + 2)
          set j := t / 2
          have hj : j < s := by omega
          by_cases hev : t % 2 = 0
          · refine ⟨3, ?_⟩
            have hu : u = ⟨6 * s + 2 + 2 * j, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hu]
            exact ReachableWithin.step (y1_to_y2 j hj)
              (ReachableWithin.step (y2_to_z j hj)
                (ReachableWithin.step z_to_c0 (ReachableWithin.refl _ 0)))
          · refine ⟨2, ?_⟩
            have hu : u = ⟨6 * s + 2 + 2 * j + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hu]
            exact ReachableWithin.step (y2_to_z j hj)
              (ReachableWithin.step z_to_c0 (ReachableWithin.refl _ 0))
  have from_c0 : ∀ v : Fin (8 * s + 2), ∃ k, ReachableWithin (B2 s hs) k ⟨0, by omega⟩ v := by
    intro v
    by_cases h1 : v.val < 6 * s
    · refine ⟨v.val, ?_⟩
      simpa using c0_reaches_cycle s hs v.val h1
    · by_cases h2 : v.val = 6 * s
      · refine ⟨2, ?_⟩
        have hv : v = ⟨6 * s, by omega⟩ := Fin.ext h2
        rw [hv]; exact c0_to_w
      · by_cases h3 : v.val = 6 * s + 1
        · refine ⟨5, ?_⟩
          have hv : v = ⟨6 * s + 1, by omega⟩ := Fin.ext h3
          rw [hv]
          exact reachable_trans c0_to_w
            (ReachableWithin.step (w_to_y1 0 (by omega))
              (ReachableWithin.step (y1_to_y2 0 (by omega))
                (ReachableWithin.step (y2_to_z 0 (by omega)) (ReachableWithin.refl _ 0))))
        · set t := v.val - (6 * s + 2)
          set j := t / 2
          have hj : j < s := by omega
          by_cases hev : t % 2 = 0
          · refine ⟨3, ?_⟩
            have hv : v = ⟨6 * s + 2 + 2 * j, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hv]
            exact reachable_trans c0_to_w
              (ReachableWithin.step (w_to_y1 j hj) (ReachableWithin.refl _ 0))
          · refine ⟨4, ?_⟩
            have hv : v = ⟨6 * s + 2 + 2 * j + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hv]
            exact reachable_trans c0_to_w
              (ReachableWithin.step (w_to_y1 j hj)
                (ReachableWithin.step (y1_to_y2 j hj) (ReachableWithin.refl _ 0)))
  intro u v
  rcases to_c0 u with ⟨k1, h1⟩
  rcases from_c0 v with ⟨k2, h2⟩
  exact ⟨k1 + k2, reachable_trans h1 h2⟩

lemma B2_isBipartite (s : ℕ) (hs : 1 ≤ s) : IsBipartite (B2 s hs) := by
  refine ⟨fun v =>
    if v.val < 6 * s then decide (v.val % 2 = 1)
    else if v.val = 6 * s then false
    else if v.val = 6 * s + 1 then true
    else decide ((v.val - (6 * s + 2)) % 2 = 0), ?_⟩
  intro u v h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, j, hj, h2⟩ | ⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩ | ⟨h1, h2⟩
  · have hv : v.val < 6 * s := by
      rw [h2]; exact Nat.mod_lt _ (by omega)
    simp only [h1, hv, ↓reduceIte, ne_eq, decide_eq_decide]
    by_cases hlast : u.val + 1 < 6 * s
    · rw [h2, Nat.mod_eq_of_lt hlast]; omega
    · have : u.val + 1 = 6 * s := by omega
      rw [h2, this, Nat.mod_self]; omega
  · simp only [h1, h3, ↓reduceIte]
    intro hc
    have : u.val % 2 = 1 := h2
    simp [this] at hc
  · have hv1 : ¬ v.val < 6 * s := by omega
    have hv2 : ¬ v.val = 6 * s := by omega
    have hv3 : ¬ v.val = 6 * s + 1 := by omega
    simp only [h1, hv1, hv2, hv3, ↓reduceIte]
    have : (v.val - (6 * s + 2)) % 2 = 0 := by omega
    simp [this]
  · have hu1 : ¬ u.val < 6 * s := by omega
    have hu2 : ¬ u.val = 6 * s := by omega
    have hu3 : ¬ u.val = 6 * s + 1 := by omega
    have hv1 : ¬ v.val < 6 * s := by omega
    have hv2 : ¬ v.val = 6 * s := by omega
    have hv3 : ¬ v.val = 6 * s + 1 := by omega
    simp only [hu1, hu2, hu3, hv1, hv2, hv3, ↓reduceIte]
    have hmod1 : (u.val - (6 * s + 2)) % 2 = 0 := by omega
    have hmod2 : (v.val - (6 * s + 2)) % 2 = 1 := by omega
    simp [hmod1, hmod2]
  · have hu1 : ¬ u.val < 6 * s := by omega
    have hu2 : ¬ u.val = 6 * s := by omega
    have hu3 : ¬ u.val = 6 * s + 1 := by omega
    simp only [hu1, hu2, hu3, h2, ↓reduceIte]
    have hmod1 : (u.val - (6 * s + 2)) % 2 = 1 := by omega
    simp [hmod1]
  · have hv1 : v.val < 6 * s := by omega
    simp only [h1, hv1, ↓reduceIte]
    simp [h2]

private lemma adj_to_cycle_pos {s : ℕ} {hs : 1 ≤ s} {u v : Fin (8 * s + 2)}
    (h : (B2 s hs).adj u v) (hv1 : 1 ≤ v.val) (hv2 : v.val < 6 * s) :
    u.val + 1 = v.val := by
  rcases h with ⟨h1, h2⟩ | ⟨_, _, h3⟩ | ⟨_, j, _, h2⟩ | ⟨j, _, _, h2⟩ | ⟨j, _, _, h2⟩ | ⟨_, h2⟩
  · by_cases hlt : u.val + 1 < 6 * s
    · rw [Nat.mod_eq_of_lt hlt] at h2; omega
    · have : u.val + 1 = 6 * s := by omega
      rw [this, Nat.mod_self] at h2; omega
  · omega
  · omega
  · omega
  · omega
  · omega

private lemma reach2_to_cycle {s : ℕ} {hs : 1 ≤ s} {u v : Fin (8 * s + 2)}
    (h : ReachableWithin (B2 s hs) 2 u v) (hv1 : 2 ≤ v.val) (hv2 : v.val < 6 * s) :
    u.val = v.val ∨ u.val + 1 = v.val ∨ u.val + 2 = v.val := by
  cases h with
  | refl => left; rfl
  | step ha1 hr1 =>
    cases hr1 with
    | refl =>
      right; left
      exact adj_to_cycle_pos ha1 (by omega) hv2
    | step ha2 hr2 =>
      cases hr2 with
      | refl =>
        have hmid := adj_to_cycle_pos ha2 (by omega) hv2
        have hfst := adj_to_cycle_pos ha1 (by omega) (by omega)
        right; right; omega

private lemma adj_to_y2 {s : ℕ} {hs : 1 ≤ s} {j : ℕ} (hj : j < s) {u : Fin (8 * s + 2)}
    (h : (B2 s hs).adj u ⟨6 * s + 2 + 2 * j + 1, by omega⟩) :
    u.val = 6 * s + 2 + 2 * j := by
  dsimp only [B2, adjB2] at h
  rcases h with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, j', _, h2⟩ | ⟨j', _, h1, h2⟩ | ⟨j', _, _, h2⟩ | ⟨_, h2⟩
  · have : (u.val + 1) % (6 * s) < 6 * s := Nat.mod_lt _ (by omega)
    omega
  · omega
  · omega
  · omega
  · omega
  · omega

private lemma adj_to_y1 {s : ℕ} {hs : 1 ≤ s} {j : ℕ} (hj : j < s) {u : Fin (8 * s + 2)}
    (h : (B2 s hs).adj u ⟨6 * s + 2 + 2 * j, by omega⟩) :
    u.val = 6 * s := by
  dsimp only [B2, adjB2] at h
  rcases h with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨h1, _, _, _⟩ | ⟨j', _, _, h2⟩ | ⟨j', _, _, h2⟩ | ⟨_, h2⟩
  · have : (u.val + 1) % (6 * s) < 6 * s := Nat.mod_lt _ (by omega)
    omega
  · omega
  · exact h1
  · omega
  · omega
  · omega

private lemma reach2_to_y2 {s : ℕ} {hs : 1 ≤ s} {j : ℕ} (hj : j < s) {u : Fin (8 * s + 2)}
    (h : ReachableWithin (B2 s hs) 2 u ⟨6 * s + 2 + 2 * j + 1, by omega⟩) :
    u.val = 6 * s ∨ u.val = 6 * s + 2 + 2 * j ∨ u.val = 6 * s + 2 + 2 * j + 1 := by
  cases h with
  | refl => right; right; rfl
  | step ha1 hr1 =>
    cases hr1 with
    | refl =>
      right; left
      exact adj_to_y2 hj ha1
    | step ha2 hr2 =>
      cases hr2 with
      | refl =>
        rename_i w
        have hw : w.val = 6 * s + 2 + 2 * j := adj_to_y2 hj ha2
        have hw' : w = ⟨6 * s + 2 + 2 * j, by omega⟩ := Fin.ext hw
        rw [hw'] at ha1
        left
        exact adj_to_y1 hj ha1

lemma B2_qkernel_card_ge (s : ℕ) (hs : 1 ≤ s) (Q : Finset (Fin (8 * s + 2)))
    (hQ : IsQKernel (B2 s hs) 2 Q) : 3 * s ≤ Q.card := by
  rcases hQ with ⟨hind, hdom⟩
  let w : Fin (8 * s + 2) := ⟨6 * s, by omega⟩
  by_cases hw : w ∈ Q
  · -- Case 2: w ∈ Q. Then no odd cycle vertex is in Q, forcing c_{2m+2} ∈ Q for all m < 3s - 1.
    let f : Fin (3 * s - 1) → Fin (8 * s + 2) := fun m => ⟨2 * m.val + 2, by omega⟩
    let S : Finset (Fin (8 * s + 2)) := insert w (Finset.univ.image f)
    have hsub : S ⊆ Q := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hw
      · rw [Finset.mem_image] at hx
        rcases hx with ⟨m, _, rfl⟩
        rcases hdom ⟨2 * m.val + 3, by omega⟩ with ⟨u, huQ, hreach⟩
        have hcases := reach2_to_cycle hreach (by dsimp; omega) (by dsimp; omega)
        dsimp at hcases
        have hno_odd : ∀ t ∈ Q, t.val < 6 * s → t.val % 2 ≠ 1 := by
          intro t htQ htlt hodd
          have hadj : (B2 s hs).adj t w := by
            right; left; exact ⟨htlt, hodd, rfl⟩
          exact hind t htQ w hw hadj
        have hu_eq : u = f m := by
          apply Fin.ext
          dsimp [f]
          rcases hcases with h0 | h1 | h2
          · exfalso; exact hno_odd u huQ (by omega) (by omega)
          · omega
          · exfalso; exact hno_odd u huQ (by omega) (by omega)
        rw [← hu_eq]
        exact huQ
    have hw_not_mem : w ∉ Finset.univ.image f := by
      intro hmem
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨m, _, heq⟩
      have : 2 * m.val + 2 = 6 * s := congrArg Fin.val heq
      omega
    have hinj : Function.Injective f := by
      intro a b hab
      apply Fin.ext
      have : 2 * a.val + 2 = 2 * b.val + 2 := congrArg Fin.val hab
      omega
    have hScard : S.card = 3 * s := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem hw_not_mem, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin]
      omega
    calc 3 * s = S.card := hScard.symm
      _ ≤ Q.card := Finset.card_le_card hsub
  · -- Case 1: w ∉ Q. Disjoint subsets QC (on cycle, ≥ 2s) and QY (on y-paths, ≥ s).
    let QC := Q.filter (fun u => u.val < 6 * s)
    let QY := Q.filter (fun u => 6 * s + 2 ≤ u.val)
    have hdisj : Disjoint QC QY := by
      rw [Finset.disjoint_filter]
      intro u _ h1 h2; omega
    have hunion : QC ∪ QY ⊆ Q := by
      intro u hu
      rw [Finset.mem_union] at hu
      rcases hu with hu | hu <;> exact (Finset.mem_filter.mp hu).1
    have hQC : 2 * s ≤ QC.card := by
      have hsurj : Finset.range (2 * s) ⊆ QC.image (fun u => u.val / 3) := by
        intro m hm
        rw [Finset.mem_range] at hm
        rcases hdom ⟨3 * m + 2, by omega⟩ with ⟨u, huQ, hreach⟩
        have hcases := reach2_to_cycle hreach (by dsimp; omega) (by dsimp; omega)
        dsimp at hcases
        rw [Finset.mem_image]
        refine ⟨u, Finset.mem_filter.mpr ⟨huQ, by omega⟩, by omega⟩
      calc 2 * s = (Finset.range (2 * s)).card := (Finset.card_range _).symm
        _ ≤ (QC.image (fun u => u.val / 3)).card := Finset.card_le_card hsurj
        _ ≤ QC.card := Finset.card_image_le
    have hQY : s ≤ QY.card := by
      have hsurj : Finset.range s ⊆ QY.image (fun u => (u.val - (6 * s + 2)) / 2) := by
        intro j hj
        rw [Finset.mem_range] at hj
        rcases hdom ⟨6 * s + 2 + 2 * j + 1, by omega⟩ with ⟨u, huQ, hreach⟩
        have hcases := reach2_to_y2 hj hreach
        have hu_ne_w : u.val ≠ 6 * s := by
          intro heq
          have huw : u = w := Fin.ext heq
          exact hw (huw ▸ huQ)
        rw [Finset.mem_image]
        refine ⟨u, Finset.mem_filter.mpr ⟨huQ, by omega⟩, by omega⟩
      calc s = (Finset.range s).card := (Finset.card_range _).symm
        _ ≤ (QY.image (fun u => (u.val - (6 * s + 2)) / 2)).card := Finset.card_le_card hsurj
        _ ≤ QY.card := Finset.card_image_le
    calc 3 * s = 2 * s + s := by omega
      _ ≤ QC.card + QY.card := Nat.add_le_add hQC hQY
      _ = (QC ∪ QY).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ Q.card := Finset.card_le_card hunion

end OMA.P_arxiv_2608_00825

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2608_00825.main) := by
  intro hmain
  rcases hmain 2 (by norm_num) ⟨1, rfl⟩ with ⟨C, hC⟩
  let s := 3 * C + 3
  have hs : 1 ≤ s := by omega
  rcases hC (8 * s + 2) (by omega) (OMA.P_arxiv_2608_00825.B2 s hs)
    (OMA.P_arxiv_2608_00825.B2_stronglyConnected s hs)
    (OMA.P_arxiv_2608_00825.B2_isBipartite s hs) with ⟨Q, hQ, hcard⟩
  have hlb := OMA.P_arxiv_2608_00825.B2_qkernel_card_ge s hs Q hQ
  omega
