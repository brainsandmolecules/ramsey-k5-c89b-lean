module

public import RamseyK5.Cert.PsdT4_3
public import RamseyK5.Cert.PsdT4_2_S7

@[expose] public section

namespace C89bRamseyK5.Cert

theorem b4_3_psd_s1 : checkKroneckerPsdSlice 80 53 4766042214 72 1180591620717411303424 8 272 34 34 b4_3_fwd b4_3_qRows = true := by decide +kernel

end C89bRamseyK5.Cert
end
