// Exact rational-applied inequalities; no production ensemble input.
const p=(a,n)=>a**BigInt(n), chk=x=>{if(!x)throw Error("replay")};
const K=(a,b,N,j)=>
 [p(a,j)*p(b,N-j)+p(a,N-j)*p(b,j),p(a,N)+p(b,N)];
let n=0;
for(let N=9;N<=32;N++)for(let j=1;j<N/2;j++)
 for(let h=1;j+h<=N/2;h++)for(let a=1n;a<8n;a++){
  const b=8n,[d]=K(a,b,N,j),[c]=K(a,b,N,j+h);
  chk(d>c&&c>0n);n++;
  for(let q=0n;q<=b;q++){
   const [u,den]=K(q,b,N,j),[v]=K(q,b,N,j+h);
   const gapNumer=v*d-c*u, gapDen=den*(d-c);
   if(q<a){chk(gapNumer<=0n);n++;continue;}
   chk(gapNumer>=0n&&gapNumer*den<=u*gapDen);n++;
   const l=Math.floor(N/3),[z,w]=K(q,b,N,l);
   chk(z*gapDen*p(b,l)>= w*gapNumer*p(a,l));n++;
   if(q===a){chk(gapNumer===0n);n++;}
   if(q===b){chk(gapNumer===gapDen);n++;}
  }
 }
console.log(n+" exact AP clock and low-band comparison checks");
