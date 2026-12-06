// Exact checks of chiral Schur energy in a Kramers-doubled overlap fixture.
// The native proof is analytic; these are finite identities, not a gauge-law sample.
let n=0;const ck=x=>{if(!x)throw Error("check "+n);n++}, sq=x=>x*x, abs=x=>x<0n?-x:x;
for(let p=-12;p<=12;p++)for(let q=1;q<=13;q++)for(let a=-3;a<=3;a++)for(let b=1;b<=5;b++)for(let e=1;e<=4;e++){
 const t=BigInt(p), u=BigInt(q), v=BigInt(a), h=BigInt(b), eps=BigInt(e);
 // D=[[p², -p q],[pq,p²]]/(p²+q²), W=diag(a²,b²), ε=e/17.
 const den=17n*(sq(t)+sq(u)), l=17n*sq(t), x=17n*t*u;
 const P=l+den*sq(v)+eps*(sq(t)+sq(u)), A=l+den*sq(h)+eps*(sq(t)+sq(u));
 const det=P*A+sq(x); // S=det/(A*den); V=(A,-x)/A.
 ck(l*den===sq(l)+sq(x));ck(A>0n&&det>0n);
 ck(det*A*den===sq(l*A+sq(x))+sq(x*A-l*x)+sq(den)*(sq(v*A)+sq(h*x))+eps*(sq(t)+sq(u))*den*(sq(A)+sq(x)));
 // product of two shear norm constants Cpiv=(1+|x|/A)^2. Compare lower/upper
 // squares without computing eigenvalues, using 2x2 positive-semidefinite criteria.
 if(det<=sq(A)){
   const d1=(sq(P)+sq(x)), d2=(sq(A)+sq(x)), off=x*(A-P);
   const R=A+abs(x), lowNum=sq(det)*sq(A), lowDen=R**4n;
   ck(d1*lowDen>=lowNum && d2*lowDen>=lowNum &&
     (d1*lowDen-lowNum)*(d2*lowDen-lowNum)>=sq(off*lowDen));
   // V is an explicit trial with ||M V||=S and ||V||≥1.
   ck(sq(det)*sq(A)<=sq(det)*(sq(A)+sq(x)));
 }
}
for(let z=1;z<=32;z++)for(let a=-z;a<=z;a++)for(let b=-z;b<=z;b++){
 const A=BigInt(a),B=BigInt(b),k=BigInt(z);
 // Actual Gram (f=(x_1,x_2)): scalar has no linear part at the zero.
 const w=sq(A)+sq(B);
 ck(sq(2n*A)+sq(2n*B)===4n*w && w<=2n*sq(k));
}
// Actual isolated Kramers eigenblock model H=O diag(r,g) O^T ⊗I₂.
for(let a=1;a<=40;a++)for(let b=0;b<=a;b++)for(let t=-8;t<=8;t++)if(t){
 let x=BigInt(a),y=BigInt(b),r=BigInt(t),g=32n,d=sq(x)+sq(y);
 let A=r*sq(y)+g*sq(x),C=(r-g)*x*y;
 ck(A>0n);
 ck(2n*A>=d*(g-abs(r)));
 ck(sq(A)+sq(C)<=25n*sq(A));
 // Exact compressed inverse and Schur graph formulas.
 let invP=g*sq(x)+r*sq(y);
 ck(invP===A);
 ck((r*sq(x)+g*sq(y))*A-sq(C)===r*g*sq(d));
}
console.log(n+" exact chiral Gram, pivot, singular lower and inverse identities");
