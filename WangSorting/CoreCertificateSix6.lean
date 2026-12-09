import WangSorting.CoreCertificateDihedral

namespace WangSorting.CoreCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

/-- All cyclic/reflected radius-six representatives for 6 runs of sizes at most 4. -/
theorem six_table_6 : check (representativeGood 6 4) 4 [] 6 = true := by decide +kernel

end WangSorting.CoreCertificate
