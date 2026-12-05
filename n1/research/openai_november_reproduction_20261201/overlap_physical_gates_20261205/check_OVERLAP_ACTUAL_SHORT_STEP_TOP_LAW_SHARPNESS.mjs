let checks=0;const ok=x=>{if(!x)throw Error("exact fixture "+checks);++checks;};
for(let x=2n;x<=41n;x++)for(let al=1n;al<=25n;al++)for(let be=1n;be<=23n;be++){
  // Initial conditioned E1/E0 = 1/x, sampled overall scale alpha.
  const A1=al,A0=x*al;
  // Final odds are at least x. Bigger high growth is allowed.
  const B1=x*x*al+be,B0=x*al;
  ok(B1*A0>=x*x*A1*B0);
  // TV of event E1 at the two masses is >= (x-1)/(x+1).
  ok((B1*A0-A1*B0)*(x+1n)>=(x-1n)*(A1+A0)*(B1+B0));
  const JA1=x+al,JA0=al+be,JB1=x+be,JB0=x+al+be;
  const MA1=A1*JA1,MA0=A0*JA0,MB1=B1*JB1,MB0=B0*JB0;
  // Exactly the literal positive conditional mark-odds product.
  ok(MB1*MA0*B0*A1*JB0*JA1===MB0*MA1*B1*A0*JB1*JA0);
}
for(let N=12n;N<=36n;N+=3n)for(let m=1n;m<=4n;m++)for(let u=0n;u<=9n;u++){
  // |sigma| = u/N^3 in the high chart, positive mass = m/N^2.
  const A=m*m,N2=N*N,N6=N2*N2*N2,N4=N2*N2,Y=u*u;
  const numer=A*(N6-Y),den=A*N6+(N4-A)*Y;
  // Exact normalized bare degree per slot: 0 <= numerator/(2 denominator) <=1/2.
  ok(numer>=0n&&den>=numer);
  if(N>=2n*u)ok(2n*numer>=den); // per-slot >=1/4 on the high chart fixtures
}
console.log(checks+" exact thermal-score odds and source cross-ratio checks");
