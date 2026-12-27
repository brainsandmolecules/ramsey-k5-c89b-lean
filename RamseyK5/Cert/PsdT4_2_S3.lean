module

public import RamseyK5.Cert.PsdT4_2
public import RamseyK5.Cert.PsdT4_2_S1

@[expose] public section

namespace C89bRamseyK5.Cert

theorem b4_2_psd_s3 : checkKroneckerPsdSlice 80 54 6352695505 72 1180591620717411303424 8 272 102 34 b4_2_fwd b4_2_qRows = true := by decide +kernel

end C89bRamseyK5.Cert
end
