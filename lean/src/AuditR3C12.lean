import C12Main

/-!
# AuditR3C12: Zero-Shadowing Audit for Unconditional R_3(C_{12}) = 24

Contains zero definitions and zero proofs. Checks every headline export of `C12Main`,
prints standard Lean axioms for each theorem, and prints full `pp.all` types for the
definition-free raw theorems (`C1.raw_r3_c12_eq_24`, `C1.raw_r3_c12_eq_24_mod`,
`C1.erdos_555_r3_c12`) so external referees can verify zero custom definitions and
zero loopholes directly from the audit transcript.
-/

#check @C1.r3_c12_upper
#print axioms C1.r3_c12_upper

#check @C1.r3_c12_le_24
#print axioms C1.r3_c12_le_24

#check @C1.r3_c12_eq_24
#print axioms C1.r3_c12_eq_24

#check @C1.r3_c12_graphRamsey_eq_24
#print axioms C1.r3_c12_graphRamsey_eq_24

#check @C1.erdos_555_r3_c12
#print axioms C1.erdos_555_r3_c12

#check @C1.raw_r3_c12_eq_24
#print axioms C1.raw_r3_c12_eq_24

#check @C1.raw_r3_c12_eq_24_mod
#print axioms C1.raw_r3_c12_eq_24_mod

set_option pp.all true in
#check @C1.raw_r3_c12_eq_24

set_option pp.all true in
#check @C1.raw_r3_c12_eq_24_mod

set_option pp.all true in
#check @C1.erdos_555_r3_c12
