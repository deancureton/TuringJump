module

public import TuringJump.Coding.Effective.Service
public import TuringJump.Coding.Priority.Fairness
public import TuringJump.Coding.Priority.ScheduleComputability

/-! Actual finite-injury trajectories and unions from the supplied column array.
The coding conclusions are not asserted by these structural lemmas. -/

@[expose] public section
namespace TuringJump.Coding

noncomputable def effectiveTrajectory (B : Set ℕ) (A : ℕ → Set ℕ) : ℕ → PriorityState :=
  priorityTrajectory (effectiveService B A)

noncomputable def effectiveUnion (B : Set ℕ) (A : ℕ → Set ℕ) (side : Bool) : ℕ → Bool :=
  priorityUnion (effectiveService B A) side

def effectiveUnionSet (B : Set ℕ) (A : ℕ → Set ℕ) (side : Bool) : Set ℕ :=
  {i | effectiveUnion B A side i = true}

theorem effectiveTrajectory_valid (B : Set ℕ) (A : ℕ → Set ℕ) (n : ℕ) :
    (effectiveTrajectory B A n).1.Valid :=
  priorityTrajectory_valid A _ (effectiveService_stronger B A) (fun t p _ => effectiveService_idle B A t p) n

theorem effectiveTrajectory_length (B : Set ℕ) (A : ℕ → Set ℕ) (n : ℕ) :
    n ≤ (effectiveTrajectory B A n).1.1.length := priorityTrajectory_length _ n

theorem effectiveUnion_extends (B : Set ℕ) (A : ℕ → Set ℕ) (side : Bool) (s : ℕ) :
    ∀ i < (if side then (effectiveTrajectory B A s).1.2.1 else
      (effectiveTrajectory B A s).1.1).length,
    effectiveUnion B A side i = wordBits
      (if side then (effectiveTrajectory B A s).1.2.1 else (effectiveTrajectory B A s).1.1) i :=
  priorityUnion_extends A _ (effectiveService_stronger B A) (fun t p _ => effectiveService_idle B A t p) side s

/-- Agreement on each column tail is realized by these same two union reals. -/
theorem effectiveUnion_eventual_agreement (B : Set ℕ) (A : ℕ → Set ℕ) (k : ℕ) :
    ∃ L, ∀ a, L ≤ Nat.pair k a → a ∈ A k →
      effectiveUnion B A false (Nat.pair k a) = effectiveUnion B A true (Nat.pair k a) :=
  priorityUnion_eventual_agreement A _ (effectiveService_stronger B A) (fun t p _ => effectiveService_idle B A t p) k

/-- Every even priority eventually has its actual completed flag set. This
follows from the constructed service and finite injury, not assumed fairness. -/
theorem effectiveTrajectory_even_eventually_done (B : Set ℕ) (A : ℕ → Set ℕ)
    (v : ℕ) (hv : v.bodd = false) :
    ∃ N, ∀ n, N ≤ n → v ∈ (effectiveTrajectory B A n).2 := by
  let service := effectiveService B A
  obtain ⟨N,hN⟩ := priorityTrajectory_eventually_no_small_injury service v
  refine ⟨max N v,?_⟩
  intro n hn
  by_contra hflag
  have hNn : N ≤ n := (Nat.le_max_left N v).trans hn
  have hvn : v < n+1 := by have := (Nat.le_max_right N v).trans hn; omega
  have hfire : 2 ≤ (service v (withCommitment (priorityTrajectory service n).1 v)).1 := by
    simp [service,effectiveService_even B A v _ hv]
  exact hN n hNn v le_rfl (priorityRound_fire_of_ready A service
    (effectiveService_stronger B A) (fun t p _ => effectiveService_idle B A t p) (n+1) v
    ((priorityTrajectory service n).1,(priorityTrajectory service n).2,none)
    (effectiveTrajectory_valid B A n) rfl hvn hflag
    (fun j hj => hN n hNn j (by omega)) hfire)


/-- The explicit union-bit computation is uniform in any total computable
service, with exactly the same oracle as that service. -/
theorem computableIn_priorityUnion {O : Set (ℕ →. ℕ)} {service : PriorityService}
    (hs : ComputableIn₂ O service) : ComputableIn₂ O (priorityUnion service) := by
  have ht := computableIn_comp_general (computableIn_priorityTrajectory hs)
    (Primrec.succ.comp (Primrec.snd : Primrec (Prod.snd (α := Bool) (β := ℕ)))).computableIn
  have hdata := computableIn_pair_general
    (Primrec.fst : Primrec (Prod.fst (α := Bool) (β := ℕ))).computableIn
    (computableIn_pair_general Primrec.snd.computableIn ht)
  have hp : Primrec (fun x : Bool × (ℕ × PriorityState) =>
      bif x.1 then x.2.2.1.2.1 else x.2.2.1.1) :=
    Primrec.cond .fst
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp .snd))))
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp .snd)))
  have hr : Primrec (fun x : Bool × (ℕ × PriorityState) =>
      wordBits (bif x.1 then x.2.2.1.2.1 else x.2.2.1.1) x.2.1) :=
    (Primrec.list_getD false).comp hp (Primrec.fst.comp .snd)
  exact (computableIn_comp_general hr.computableIn hdata).of_eq (by
    rintro ⟨side,n⟩
    cases side <;> rfl)

/-- Both actual union reals are jointly computed in B-prime, by reading their
explicit stage i+1. No last-injury information is queried. -/
theorem computableIn_effectiveUnion (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ComputableIn₂ {oracle (setJump B)} (effectiveUnion B A) := by
  have h := computableIn_priorityUnion (computableIn_effectiveService B A hA)
  exact h.of_eq (fun _ => rfl)

/-- The constructed pair has the required jump bound from a genuinely uniform presentation of the
original columns. This result establishes the jump bound, independently of the coding clauses. -/
theorem effectiveUnionSet_reducible_jump (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) (side : Bool) :
    SetReducible (effectiveUnionSet B A side) (setJump B) := by
  classical
  have hu := computableIn_comp_general (computableIn_effectiveUnion B A hA)
    ((Primrec.const side).pair Primrec.id).computableIn
  have hn := computableIn_comp_general
    (Primrec.dom_bool (fun b => bif b then (1 : ℕ) else 0)).computableIn hu
  exact hn.of_eq (by
    intro i
    cases he : effectiveUnion B A side i <;> simp [oracle,characteristic,effectiveUnionSet,he])

end TuringJump.Coding
