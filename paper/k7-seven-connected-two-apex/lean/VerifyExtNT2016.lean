import Paper2.ExtNT2016

#print axioms Paper2.ExtNT2016.exists_vaneBag
#print axioms Paper2.ExtNT2016.vaneRegions_disjoint
#print axioms Paper2.ExtNT2016.exists_rooted_pinwheel_minor
#print axioms Paper2.ExtNT2016.pinwheel_isIsoMinor
#print axioms Paper2.ExtNT2016.exists_fullCast_of_not_united
#print axioms Paper2.ExtNT2016.united_or_fullCast
#print axioms Paper2.ExtNT2016.exists_omitted_vanes
#print axioms Paper2.ExtNT2016.exists_vaneChord_minor_of_united
#print axioms Paper2.ExtNT2016.mobius_of_vaneChord
#print axioms Paper2.ExtNT2016.hasK7Minor_of_united
#print axioms Paper2.ExtNT2016.fourConnected_delete_hubs
#print axioms Paper2.ExtNT2016.nt2016_10_2_iff_fullCastPlanarity

/- The face-society module imports the GM09 drawing development separately.
   Build it with `LEAN_NUM_THREADS=3 lake --fail-fast build +Paper2.ExtNT2016.FaceSociety`.
   In a Lean file importing that module, audit
   `#print axioms Paper2.ExtNT2016.faceSociety_fourConnected` and
   `#print axioms Paper2.ExtNT2016.faceSociety_rural_or_cross`.
-/
