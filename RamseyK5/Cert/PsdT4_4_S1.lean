module

public import RamseyK5.Cert.PsdT4_4
public import RamseyK5.Cert.PsdT4_3_S7

@[expose] public section

namespace C89bRamseyK5.Cert

theorem b4_4_psd_s1 : checkKroneckerPsdSlice 80 51 6884183792 72 1180591620717411303424 8 272 34 34 b4_4_fwd b4_4_qRows = true := by decide +kernel

end C89bRamseyK5.Cert
end
