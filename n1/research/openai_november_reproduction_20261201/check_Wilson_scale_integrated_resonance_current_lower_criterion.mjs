// Exact BigInt exterior/cofactor, scale integration and original AP free identities.
let checks=0;
const ck=(v,s)=>{if(!v)throw Error(s);checks++;};
const I=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>BigInt(i===j)));
const Z=I.map(r=>r.map(()=>0n));
function skew(a,b,c,d,e,f){return [[0n,a,b,c],[-a,0n,d,e],[-b,-d,0n,f],[-c,-e,-f,0n]];}
const star=A=>skew(A[2][3],-A[1][3],A[1][2],A[0][3],-A[0][2],A[0][1]);
const pf=A=>A[0][1]*A[2][3]-A[0][2]*A[1][3]+A[0][3]*A[1][2];
const sc=(x,A)=>A.map(r=>r.map(y=>x*y));
const add=(A,B)=>A.map((r,i)=>r.map((v,j)=>v+B[i][j]));
const prod=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((a,v,k)=>a+v*B[k][j],0n)));
const same=(A,B,s)=>A.forEach((row,i)=>row.forEach((v,j)=>ck(v===B[i][j],s)));
const J=skew(1n,0n,0n,0n,0n,1n),K=skew(0n,1n,0n,0n,-1n,0n);
same(star(J),J,'J self dual');
same(star(K),K,'K self dual');
same(prod(J,J),sc(-1n,I),'J square');
same(prod(K,K),sc(-1n,I),'K square');
same(add(prod(J,K),prod(K,J)),Z,'quaternion');
for(let q=1n;q<=180n;q++){
 const x=q%13n-6n,e=q%17n+1n;
 const A=add(sc(x,J),sc(e,K)),R=skew(q%4n,-(q%11n),q%7n,-(q%5n),q%9n,3n-q%3n),F=add(A,R);
 ck(pf(A)===x*x+e*e,'positive unperturbed pf');
 same(prod(A,A),sc(-(x*x+e*e),I),'original avoided mass singular square');
 same(star(F),add(star(A),star(R)),'error cofactor linear; not nonlinear inverse division');
 same(prod(F,star(F)),sc(-pf(F),I),'full skew pf cofactor identity');
 same(prod(star(F),F),sc(-pf(F),I),'full skew pf cofactor reverse identity');
 const row=[[1n,q%7n,2n,q%8n]],col=[[q%5n],[1n],[-2n],[q%11n]];
 const lee=prod(prod(row,sc(-1n,J)),col)[0][0],tee=prod(prod(row,sc(-1n,K)),col)[0][0];
 ck(prod(prod(row,sc(-1n,star(A))),col)[0][0]===x*lee+e*tee,'longitudinal/transverse marked residue');
}
const polyAdd=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,j)=>(a[j]||0n)+(b[j]||0n));
const polyMul=(a,b)=>{const z=Array(a.length+b.length-1).fill(0n);a.forEach((a,i)=>b.forEach((b,j)=>z[i+j]+=a*b));return z;};
// Integrals times 60 over symmetric interval, exact for the fixture polynomial degrees.
const int60=(a,r)=>a.reduce((s,v,j)=>j%2?s:s+(120n/BigInt(j+1))*v*r**BigInt(j+1),0n);
for(let q=1n;q<=200n;q++){
 const epi=q%9n+1n,d=q%3n+1n,r=epi*d,b0=10n*r+q%13n+1n,b1=q%7n-3n;
 const l0=q%15n-7n,l1=q%5n-2n,T=1n+q%4n,C=q%11n-5n;
 const B=[b0,b1],L=[l0,l1],P=[epi*epi,0n,1n];
 const odd=polyMul([0n,1n],polyMul(B,L));
 const tr=polyMul([epi*T],B), ct=polyMul([C],polyMul(P,B));
 const exact=int60(polyAdd(polyAdd(odd,tr),ct),r);
 const sum=40n*r**3n*(b0*l1+b1*l0)+120n*r*epi*T*b0+40n*r*C*b0*(r*r+3n*epi*epi);
 ck(exact===sum,'coarea paired integrated numerator with all contacts');
 ck(int60(polyMul(P,B),r)===40n*r*b0*(r*r+3n*epi*epi),'physical matching integrated Pf measure');
 ck(int60(tr,r)===120n*r*epi*T*b0,'even transverse measure');
 ck(int60(polyMul([0n,1n],B),r)===40n*b1*r**3n,'mirror pair loss starts at cubic');
 // Polynomial algebra for the genuine AP Wilson p=0 squared singular value,
 // with rational exact trigonometric test (not using these angles as physical modes).
 const den=q*q+37n**2n,c=37n**2n-q*q,s=74n*q,md=q%12n-6n;
 ck(c*c+s*s===den*den,'exact trig circle');
 ck(((md+1n)*den-c)**2n+s*s===md*md*den*den+2n*(md+1n)*(den-c)*den,'original free AP Wilson double arc dispersion');
}
console.log(checks+' exact exterior/cofactor, integrated mirror/contact and original Wilson AP identities passed.');
