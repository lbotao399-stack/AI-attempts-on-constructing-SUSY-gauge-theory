// Exact signed paired open-arc residue and angular tangent contraction arithmetic.
let n=0;const ck=x=>{if(!x)throw Error("check "+n);n++};
for(let i=-32n;i<=32n;i++)for(let j=-32n;j<=32n;j++)if(i!==j){
 // Rational unit-circle samples tan(theta_i/2)=i/256.
 const p=256n, ci=p*p-i*i, si=2n*p*i, cj=p*p-j*j,sj=2n*p*j;
 const sinji=sj*ci-cj*si, Ei=100n+i, Ej=100n+j;
 ck(sinji*(Ej*Ej-Ei*Ei)>0n);
}
for(let u=-12n;u<=12n;u++)for(let c=1n;c<=12n;c++)for(let x=-2n;x<=2n;x++)for(let y=-2n;y<=2n;y++){
 // z=i*c*u+(x+i*y)*u². Im(conj(z) z')=-c*x*u².
 const A=x*u*u,B=c*u+y*u*u,dA=2n*x*u,dB=c+2n*y*u;
 ck(A*dB-B*dA===-c*x*u*u);
}
for(let u=-16n;u<=16n;u++)for(let v=1n;v<=24n;v++){
 const q=32n,Q=61n,cu=q*q-u*u,su=2n*q*u,cv=Q*Q-v*v,sv=2n*Q*v;
 const plus=cu*cv-su*sv,minus=cu*cv+su*sv;
 ck(minus-plus===2n*su*sv);
}
if(typeof console!=="undefined")console.log(n+" exact identities");n