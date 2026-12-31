import Solution
import Lean

/- Extra editorial check for the 88 library statements. After replacing
AuxSpec by Birrell in constant names, compare the complete theorem types,
including section variables, implicit premises and instance arguments.
The ordinary kernel proofs independently justify use of the definitions. -/
open Lean Elab Command Meta
run_cmd do
  let env ← getEnv
  let targets := [
    "AuxSpec.lemma4",
    "AuxSpec.lemma4_average",
    "AuxSpec.Monitor.fixed_pass_maximum",
    "AuxSpec.Monitor.fixed_minima",
    "AuxSpec.Monitor.compact_densities",
    "AuxSpec.Monitor.gameMean_density",
    "AuxSpec.Monitor.gameMean_const",
    "AuxSpec.Five.receivers_compact",
    "AuxSpec.Five.receivers_nonempty",
    "AuxSpec.Five.continuous_score",
    "AuxSpec.Five.plays_iff",
    "AuxSpec.Decode.AppendixC_secant",
    "AuxSpec.Monitor.shared_average",
    "AuxSpec.Monitor.rank_maximum",
    "AuxSpec.Monitor.corollary2",
    "AuxSpec.Monitor.intercept_necessary",
    "AuxSpec.Decode.AppendixC_witness",
    "AuxSpec.Decode.AppendixC_binary",
    "AuxSpec.Decode.AppendixC",
    "AuxSpec.Lat.lemma11_attains",
    "AuxSpec.Lat.planar_optimum",
    "AuxSpec.Lat.lemma11",
    "AuxSpec.Lat.proposition12",
    "AuxSpec.Decode.Att.appendixC",
    "AuxSpec.B7_attainment",
    "AuxSpec.B8_attainment",
    "AuxSpec.qutrit_attainment",
    "AuxSpec.Five.theorem5",
    "AuxSpec.Five.theorem5_average",
    "AuxSpec.Nine.strip_line",
    "AuxSpec.Nine.strip_lower",
    "AuxSpec.Nine.table_score",
    "AuxSpec.Nine.Play.line",
    "AuxSpec.Nine.proposition9",
    "AuxSpec.Nine.windows",
    "AuxSpec.Ten.proposition10",
    "AuxSpec.Cal.spectral_criterion",
    "AuxSpec.Cal.coherent_failure",
    "AuxSpec.Cal.kraus_born",
    "AuxSpec.Cal.handoff_trial",
    "AuxSpec.Cal.exterior_amplitude",
    "AuxSpec.Cal.switch_rejection",
    "AuxSpec.Cal.persistent_switch",
    "AuxSpec.Cal.trusted_audit",
    "AuxSpec.Cal.conditional_audit",
    "AuxSpec.Monitor.theorem1",
    "AuxSpec.Monitor.theorem1_formula",
    "AuxSpec.Monitor.uniform_minimum",
    "AuxSpec.theorem3_maximum",
    "AuxSpec.Six.corollary6",
    "AuxSpec.Six.proposition7",
    "AuxSpec.Eight.theorem8",
    "AuxSpec.Eight.full_auxiliary_budget",
    "AuxSpec.Eight.strict_intercept",
    "AuxSpec.Eight.middle_strict",
    "AuxSpec.Eight.example_score",
    "AuxSpec.Eight.example_lower",
    "AuxSpec.Eight.restricted_maximum",
    "AuxSpec.Eight.example_plane_bound",
    "AuxSpec.Eight.example_restricted",
    "AuxSpec.Eight.example_gap",
    "AuxSpec.Eight.rank_three_necessary",
    "AuxSpec.Eight.theorem8_ranks",
    "AuxSpec.unique_binary_effects",
    "AuxSpec.theorem3_equality",
    "AuxSpec.theorem3_ae",
    "AuxSpec.theorem3_unique_ae",
    "AuxSpec.Stat.estimator_mean",
    "AuxSpec.Stat.baseline3_null",
    "AuxSpec.Stat.baseline8_null",
    "AuxSpec.Stat.revised8_null",
    "AuxSpec.Stat.revised_null",
    "AuxSpec.Stat.audited_null",
    "AuxSpec.Stat.sample_of_draws",
    "AuxSpec.Stat.stochastic_completion",
    "AuxSpec.Stat.anytime",
    "AuxSpec.Stat.Protocol.validity",
    "AuxSpec.Stat.baseline3_short_certificate",
    "AuxSpec.Stat.baseline8_short_certificate",
    "AuxSpec.Stat.UpperRow.numbers",
    "AuxSpec.Stat.UpperRow.endpoint",
    "AuxSpec.Stat.UpperRow.markov",
    "AuxSpec.Stat.UpperRow.bounded",
    "AuxSpec.Stat.shortened_numbers",
    "AuxSpec.Stat.baseline3_short_miss",
    "AuxSpec.Stat.baseline8_short_miss",
    "AuxSpec.Trit.facet",
    "AuxSpec.Trit.classical_trit"]
  for s in targets do
    let name := s.toName
    let original := (s.replace "AuxSpec." "Birrell.").toName
    let some a := env.find? name | throwError "missing {name}"
    let some b := env.find? original | throwError "missing {original}"
    let translated := a.type.replace fun e =>
      match e with
      | .const k us =>
        if k.toString.startsWith "AuxSpec." then
          some (.const (k.toString.replace "AuxSpec." "Birrell.").toName us)
        else none
      | _ => none
    if translated == b.type then
      IO.println s!"same {s}"
    else
      let ok ← liftTermElabM <| isDefEq translated b.type
      unless ok do throwError "different signatures {s}: {translated} vs {b.type}"
      IO.println s!"definitionally equal {s}"
