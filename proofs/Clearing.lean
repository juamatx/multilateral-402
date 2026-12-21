/-
  multilateral-402: Unbounded Formal Proofs in Lean 4
  ===================================================
  Machine-checked, zero-dependency Lean 4 theorems proving that multilateral
  cycle clearing preserves exact net balances, global zero-sum conservation,
  Sybil wash-trade isolation, and one-way consumer non-cancellation for:

    - ARBITRARY number of participants (unbounded N : Nat)
    - ARBITRARY cycle lengths (unbounded k : Nat)
    - ARBITRARY obligation amounts (unbounded Nat micro-USD)
    - ARBITRARY number of clearing rounds (unbounded m : Nat)

  Verify locally in < 1 second with zero external dependencies:
      lean proofs/Clearing.lean
-/

namespace Multilateral402

/-- An obligation graph over unbounded participant IDs (`Nat`), where `G u v`
    is the micro-USD owed by reader `u` to publisher `v`. -/
abbrev Graph := Nat → Nat → Nat

/-- Total micro-USD owed TO participant `v` by all participants in `nodes`. -/
def inflow (G : Graph) : List Nat → Nat → Nat
  | [], _ => 0
  | u :: us, v => G u v + inflow G us v

/-- Total micro-USD owed BY participant `v` to all participants in `nodes`. -/
def outflow (G : Graph) : List Nat → Nat → Nat
  | [], _ => 0
  | u :: us, v => G v u + outflow G us v

/-- Exact signed net balance of participant `v` (`inflow - outflow`). -/
def netBalance (G : Graph) (nodes : List Nat) (v : Nat) : Int :=
  (inflow G nodes v : Int) - (outflow G nodes v : Int)

/-- Sum of `f u` over a finite list of participants `nodes`. -/
def sumOver : List Nat → (Nat → Int) → Int
  | [], _ => 0
  | u :: us, f => f u + sumOver us f

/-- Subtract `w` micro-USD from directed edge `(a, b)`. -/
def subEdge (G : Graph) (a b w : Nat) : Graph :=
  fun u v => if u = a ∧ v = b then G u v - w else G u v

/-- Subtract `w` micro-USD along a list of directed edges `edges`. -/
def subEdges (G : Graph) : List (Nat × Nat) → Nat → Graph
  | [], _ => G
  | e :: rest, w => subEdges (subEdge G e.1 e.2 w) rest w

/-- Count how many times `v` appears as an edge source in `edges`. -/
def outCount : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | e :: rest, v => (if e.1 = v then 1 else 0) + outCount rest v

/-- Count how many times `v` appears as an edge target in `edges`. -/
def inCount : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | e :: rest, v => (if e.2 = v then 1 else 0) + inCount rest v

/-- A list of edges is a balanced Eulerian cycle / circulation if every
    participant has equal in-degree and out-degree along the cycle. -/
def IsBalancedCycle (edges : List (Nat × Nat)) : Prop :=
  ∀ v : Nat, inCount edges v = outCount edges v

/-- Every edge in `edges` has endpoints inside `nodes` and carries at least `w`
    micro-USD at the point it is subtracted. -/
inductive ValidEdgeSubtraction (nodes : List Nat) : Graph → List (Nat × Nat) → Nat → Prop where
  | nil (G : Graph) (w : Nat) : ValidEdgeSubtraction nodes G [] w
  | cons {G : Graph} {a b w : Nat} {rest : List (Nat × Nat)}
      (ha : a ∈ nodes)
      (hb : b ∈ nodes)
      (hle : w ≤ G a b)
      (hrest : ValidEdgeSubtraction nodes (subEdge G a b w) rest w) :
      ValidEdgeSubtraction nodes G ((a, b) :: rest) w

/-! ### Helper Lemmas -/

private theorem inflow_cast (G : Graph) (nodes : List Nat) (v : Nat) :
    (inflow G nodes v : Int) = sumOver nodes (fun u => (G u v : Int)) := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
    simp [inflow, sumOver, ih, Int.natCast_add]

private theorem outflow_cast (G : Graph) (nodes : List Nat) (v : Nat) :
    (outflow G nodes v : Int) = sumOver nodes (fun u => (G v u : Int)) := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
    simp [outflow, sumOver, ih, Int.natCast_add]

private theorem sumOver_add (nodes : List Nat) (f g : Nat → Int) :
    sumOver nodes (fun u => f u + g u) = sumOver nodes f + sumOver nodes g := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOver]
    rw [ih]
    omega

private theorem sumOver_sub (nodes : List Nat) (f g : Nat → Int) :
    sumOver nodes (fun u => f u - g u) = sumOver nodes f - sumOver nodes g := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOver]
    rw [ih]
    omega

private theorem sumOver_zero (nodes : List Nat) :
    sumOver nodes (fun _ => (0 : Int)) = 0 := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
    simp [sumOver, ih]

private theorem sumOver_swap (xs ys : List Nat) (f : Nat → Nat → Int) :
    sumOver xs (fun u => sumOver ys (fun v => f u v)) =
      sumOver ys (fun v => sumOver xs (fun u => f u v)) := by
  induction xs with
  | nil =>
    simp only [sumOver]
    symm
    exact sumOver_zero ys
  | cons x xs' ihx =>
    simp only [sumOver]
    rw [ihx, ← sumOver_add]

private theorem inflow_subEdge_not_mem
    (G : Graph) (nodes : List Nat) (a b w v : Nat) (hnot : a ∉ nodes) :
    inflow (subEdge G a b w) nodes v = inflow G nodes v := by
  induction nodes with
  | nil => rfl
  | cons y ys ih =>
    have hya : y ≠ a := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot_ys : a ∉ ys := fun h => hnot (List.mem_cons_of_mem y h)
    simp only [inflow, subEdge]
    have hcond : ¬(y = a ∧ v = b) := fun h => hya h.1
    simp only [hcond, ↓reduceIte]
    rw [ih hnot_ys]

private theorem outflow_subEdge_not_mem
    (G : Graph) (nodes : List Nat) (a b w v : Nat) (hnot : b ∉ nodes) :
    outflow (subEdge G a b w) nodes v = outflow G nodes v := by
  induction nodes with
  | nil => rfl
  | cons y ys ih =>
    have hyb : y ≠ b := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot_ys : b ∉ ys := fun h => hnot (List.mem_cons_of_mem y h)
    simp only [outflow, subEdge]
    have hcond : ¬(v = a ∧ y = b) := fun h => hyb h.2
    simp only [hcond, ↓reduceIte]
    rw [ih hnot_ys]

private theorem inflow_subEdge_of_nodup
    (G : Graph) (nodes : List Nat) (hnodup : nodes.Nodup)
    (a b w v : Nat) (ha : a ∈ nodes) (hle : w ≤ G a b) :
    (inflow (subEdge G a b w) nodes v : Int) =
      (inflow G nodes v : Int) - (if v = b then (w : Int) else 0) := by
  induction nodes with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hx_not_in, hxs_nodup⟩
    simp only [inflow, Int.natCast_add]
    by_cases hxa : x = a
    · subst hxa
      rw [inflow_subEdge_not_mem G xs x b w v hx_not_in]
      by_cases hvb : v = b
      · subst hvb
        simp only [subEdge, and_self, ↓reduceIte]
        have hcast : ((G x v - w : Nat) : Int) = (G x v : Int) - (w : Int) := Int.ofNat_sub hle
        omega
      · simp only [subEdge, hvb, and_false, ↓reduceIte]
        omega
    · have ha_xs : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact absurd rfl hxa
        · exact hmem
      have hhead : subEdge G a b w x v = G x v := by
        simp only [subEdge]
        have hcond : ¬(x = a ∧ v = b) := fun h => hxa h.1
        simp only [hcond, ↓reduceIte]
      rw [hhead, ih hxs_nodup ha_xs]
      omega

private theorem outflow_subEdge_of_nodup
    (G : Graph) (nodes : List Nat) (hnodup : nodes.Nodup)
    (a b w v : Nat) (hb : b ∈ nodes) (hle : w ≤ G a b) :
    (outflow (subEdge G a b w) nodes v : Int) =
      (outflow G nodes v : Int) - (if v = a then (w : Int) else 0) := by
  induction nodes with
  | nil => cases hb
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hx_not_in, hxs_nodup⟩
    simp only [outflow, Int.natCast_add]
    by_cases hxb : x = b
    · subst hxb
      rw [outflow_subEdge_not_mem G xs a x w v hx_not_in]
      by_cases hva : v = a
      · subst hva
        simp only [subEdge, and_self, ↓reduceIte]
        have hcast : ((G v x - w : Nat) : Int) = (G v x : Int) - (w : Int) := Int.ofNat_sub hle
        omega
      · simp only [subEdge, hva, false_and, ↓reduceIte]
        omega
    · have hb_xs : b ∈ xs := by
        rcases List.mem_cons.mp hb with rfl | hmem
        · exact absurd rfl hxb
        · exact hmem
      have hhead : subEdge G a b w v x = G v x := by
        simp only [subEdge]
        have hcond : ¬(v = a ∧ x = b) := fun h => hxb h.2
        simp only [hcond, ↓reduceIte]
      rw [hhead, ih hxs_nodup hb_xs]
      omega

private theorem netBalance_subEdges
    (G : Graph) (nodes : List Nat) (hnodup : nodes.Nodup)
    (edges : List (Nat × Nat)) (w : Nat) (hvalid : ValidEdgeSubtraction nodes G edges w)
    (v : Nat) :
    netBalance (subEdges G edges w) nodes v =
      netBalance G nodes v -
        (inCount edges v : Int) * (w : Int) +
        (outCount edges v : Int) * (w : Int) := by
  induction hvalid with
  | nil G w =>
    simp [subEdges, inCount, outCount]
  | @cons G a b w rest ha hb hle hrest ih =>
    simp only [subEdges]
    rw [ih]
    unfold netBalance
    rw [inflow_subEdge_of_nodup G nodes hnodup a b w v ha hle]
    rw [outflow_subEdge_of_nodup G nodes hnodup a b w v hb hle]
    simp only [inCount, outCount]
    by_cases hvb : v = b
    · subst hvb
      by_cases hba : v = a
      · subst hba
        simp [Int.natCast_add, Int.add_mul]
        omega
      · have hab : a ≠ v := fun h => hba h.symm
        simp [hba, hab, Int.natCast_add, Int.add_mul]
        omega
    · by_cases hva : v = a
      · subst hva
        have hbv : b ≠ v := fun h => hvb h.symm
        simp [hvb, hbv, Int.natCast_add, Int.add_mul]
        omega
      · have hbv : b ≠ v := fun h => hvb h.symm
        have hav : a ≠ v := fun h => hva h.symm
        simp [hvb, hva, hbv, hav]

/-! ### Main Unbounded Theorems -/

/-- **Theorem 1 (Global Zero-Sum Conservation, Unbounded N):**
    For any obligation graph `G` and any finite participant set `nodes`,
    the sum of all participants' signed net balances is strictly `0`. -/
theorem netBalance_sum_zero (G : Graph) (nodes : List Nat) :
    sumOver nodes (fun v => netBalance G nodes v) = 0 := by
  unfold netBalance
  rw [sumOver_sub]
  have h1 : sumOver nodes (fun v => (inflow G nodes v : Int)) =
      sumOver nodes (fun v => sumOver nodes (fun u => (G u v : Int))) := by
    congr 1
    funext v
    exact inflow_cast G nodes v
  have h2 : sumOver nodes (fun v => (outflow G nodes v : Int)) =
      sumOver nodes (fun v => sumOver nodes (fun u => (G v u : Int))) := by
    congr 1
    funext v
    exact outflow_cast G nodes v
  rw [h1, h2, sumOver_swap]
  omega

/-- **Theorem 2 (Single-Cycle Clearing Conservation, Unbounded N and Cycle Length k):**
    Subtracting any valid bottleneck weight `w` along any balanced cycle `edges`
    preserves every single participant's exact net balance. -/
theorem cancelCycle_preserves_netBalance
    (G : Graph) (nodes : List Nat) (hnodup : nodes.Nodup)
    (edges : List (Nat × Nat)) (w : Nat)
    (hbal : IsBalancedCycle edges)
    (hvalid : ValidEdgeSubtraction nodes G edges w)
    (v : Nat) :
    netBalance (subEdges G edges w) nodes v = netBalance G nodes v := by
  rw [netBalance_subEdges G nodes hnodup edges w hvalid v]
  rw [hbal v]
  omega

/-- Multi-round clearing schedule: apply any finite sequence of valid cycle cancellations. -/
inductive ValidSchedule (nodes : List Nat) : Graph → List (List (Nat × Nat) × Nat) → Graph → Prop where
  | nil (G : Graph) : ValidSchedule nodes G [] G
  | cons {G G' : Graph} {edges : List (Nat × Nat)} {w : Nat}
      {rest : List (List (Nat × Nat) × Nat)}
      (hbal : IsBalancedCycle edges)
      (hvalid : ValidEdgeSubtraction nodes G edges w)
      (hrest : ValidSchedule nodes (subEdges G edges w) rest G') :
      ValidSchedule nodes G ((edges, w) :: rest) G'

/-- **Theorem 3 (Full Multi-Round Clearing Invariance, Unbounded Rounds m):**
    Any finite sequence of valid multilateral cycle cancellations preserves
    every participant's exact net position. -/
theorem cancelSchedule_preserves_netBalance
    (nodes : List Nat) (hnodup : nodes.Nodup)
    {G G' : Graph} {sched : List (List (Nat × Nat) × Nat)}
    (hsched : ValidSchedule nodes G sched G')
    (v : Nat) :
    netBalance G' nodes v = netBalance G nodes v := by
  induction hsched with
  | nil G => rfl
  | @cons G G' edges w rest hbal hvalid _ ih =>
    rw [ih]
    exact cancelCycle_preserves_netBalance G nodes hnodup edges w hbal hvalid v

/-- **Theorem 4 (Sybil Wash-Trade Isolation, Unbounded Sybil Ring & Volume):**
    If a cycle `edges` contains no edge targeting honest publisher `h`
    (for instance, any fake loop strictly among Sybil bots), canceling any
    amount `w` along that cycle leaves every obligation `G u h` owed to `h`
    completely untouched. -/
theorem sybil_cycle_cannot_reduce_honest_edge
    (G : Graph) (edges : List (Nat × Nat)) (w u h : Nat)
    (hdisjoint : ∀ e ∈ edges, e.2 ≠ h) :
    subEdges G edges w u h = G u h := by
  induction edges generalizing G with
  | nil => rfl
  | cons e rest ih =>
    simp only [subEdges]
    have he : e.2 ≠ h := hdisjoint e List.mem_cons_self
    have hrest : ∀ e' ∈ rest, e'.2 ≠ h :=
      fun e' hm => hdisjoint e' (List.mem_cons_of_mem e hm)
    rw [ih (subEdge G e.1 e.2 w) hrest]
    simp only [subEdge]
    have hcond : ¬(u = e.1 ∧ h = e.2) := fun hc => he hc.2.symm
    simp only [hcond, ↓reduceIte]

private theorem edge_mem_of_valid_pos
    {nodes : List Nat} {G : Graph} {edges : List (Nat × Nat)} {w : Nat}
    (hvalid : ValidEdgeSubtraction nodes G edges w)
    (hw : 0 < w)
    {a b : Nat} (hmem : (a, b) ∈ edges) :
    0 < G a b := by
  induction hvalid with
  | nil => cases hmem
  | @cons G x y w rest hx hy hle hrest ih =>
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with ha hb
      subst ha; subst hb
      omega
    · have hsub : 0 < subEdge G x y w a b := ih hw htail
      by_cases hcond : a = x ∧ b = y
      · rcases hcond with ⟨rfl, rfl⟩
        simp only [subEdge, and_self, ↓reduceIte] at hsub
        omega
      · simp only [subEdge, hcond, ↓reduceIte] at hsub
        exact hsub

private theorem exists_in_edge_of_outCount_pos
    (edges : List (Nat × Nat)) (L : Nat) (hbal : IsBalancedCycle edges)
    (hout : 0 < outCount edges L) :
    ∃ u : Nat, (u, L) ∈ edges := by
  have hin : 0 < inCount edges L := by
    rw [hbal L]
    exact hout
  clear hbal hout
  induction edges with
  | nil =>
    simp [inCount] at hin
  | cons e rest ih =>
    simp only [inCount] at hin
    by_cases he : e.2 = L
    · exact ⟨e.1, by cases e; simp at he; subst he; exact List.mem_cons_self⟩
    · simp only [he, ↓reduceIte, Nat.zero_add] at hin
      rcases ih hin with ⟨u, hm⟩
      exact ⟨u, List.mem_cons_of_mem e hm⟩

private theorem outCount_pos_of_mem
    (edges : List (Nat × Nat)) {L p : Nat} (hmem : (L, p) ∈ edges) :
    0 < outCount edges L := by
  induction edges with
  | nil => cases hmem
  | cons e rest ih =>
    simp only [outCount]
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp only [↓reduceIte]
      omega
    · have h := ih htail
      omega

/-- **Theorem 5 (One-Way Extractive Consumer Non-Cancellation):**
    If participant `L` has zero incoming obligations (`∀ u, G u L = 0`), then
    no valid positive-weight balanced cycle can touch any outgoing obligation
    `G L p` owed by `L` to any publisher `p`: 0% of `L`'s bill can be canceled. -/
theorem one_way_consumer_zero_cancellation
    (G : Graph) (nodes : List Nat) (edges : List (Nat × Nat)) (w L p : Nat)
    (hzero_in : ∀ u : Nat, G u L = 0)
    (hbal : IsBalancedCycle edges)
    (hvalid : ValidEdgeSubtraction nodes G edges w)
    (hw : 0 < w) :
    subEdges G edges w L p = G L p := by
  have hno_out : ∀ e ∈ edges, e.1 ≠ L := by
    intro e hm hsrc
    have hout : 0 < outCount edges L := by
      cases e with
      | mk a b =>
        simp at hsrc
        subst hsrc
        exact outCount_pos_of_mem edges hm
    rcases exists_in_edge_of_outCount_pos edges L hbal hout with ⟨u, hin_mem⟩
    have hpos : 0 < G u L := edge_mem_of_valid_pos hvalid hw hin_mem
    have hz : G u L = 0 := hzero_in u
    omega
  clear hzero_in hbal hvalid hw
  induction edges generalizing G with
  | nil => rfl
  | cons e rest ih =>
    simp only [subEdges]
    have he : e.1 ≠ L := hno_out e List.mem_cons_self
    have hrest : ∀ e' ∈ rest, e'.1 ≠ L :=
      fun e' hm => hno_out e' (List.mem_cons_of_mem e hm)
    rw [ih (subEdge G e.1 e.2 w) hrest]
    simp only [subEdge]
    have hcond : ¬(L = e.1 ∧ p = e.2) := fun hc => he hc.1.symm
    simp only [hcond, ↓reduceIte]

end Multilateral402

-- Verify zero `sorryAx` or custom axioms across all five theorems
#print axioms Multilateral402.netBalance_sum_zero
#print axioms Multilateral402.cancelCycle_preserves_netBalance
#print axioms Multilateral402.cancelSchedule_preserves_netBalance
#print axioms Multilateral402.sybil_cycle_cannot_reduce_honest_edge
#print axioms Multilateral402.one_way_consumer_zero_cancellation
