const n=6, dim=4, N=n**dim, stride=[1,n,n*n,n*n*n];
const plus=(s,j,dx)=>s+stride[j]*((((Math.floor(s/stride[j])%n+dx)%n+n)%n)-(Math.floor(s/stride[j])%n));
let z=532965, checks=0;
const rand=()=>{z=(1664525*z+1013904223)>>>0;return BigInt((z>>>8)%257-128);};
const a=Array.from({length:N},()=>Array.from({length:dim},rand));
const d=(a,s,i,j)=>a[plus(s,i,1)][j]-a[s][j]-a[plus(s,j,1)][i]+a[s][i];
const dstarD=(a,s,i)=>Array.from({length:dim},(_,j)=>d(a,s,i,j)-d(a,plus(s,j,-1),i,j)).reduce((x,y)=>x+y,0n);
const staple=(a,s,i,j,sig)=>sig===1
 ? a[s][j]+a[plus(s,j,1)][i]-a[plus(s,i,1)][j]
 : -a[plus(s,j,-1)][j]+a[plus(s,j,-1)][i]+a[plus(plus(s,j,-1),i,1)][j];
const sumStap=(a,s,i)=>Array.from({length:dim},(_,j)=>j===i?0n:staple(a,s,i,j,1)+staple(a,s,i,j,-1)).reduce((x,y)=>x+y,0n);
for(let s=0;s<N;s++)for(let i=0;i<dim;i++){
 if(sumStap(a,s,i)!==6n*a[s][i]-dstarD(a,s,i))throw Error("staple cochain sign");
 checks++;
}
const v=Array.from({length:N},(_,s)=>{const phase=Array.from({length:dim},(_,i)=>s/stride[i]|0).reduce((x,y)=>x+y,0)%2===0?1n:-1n;return [phase,-phase,0n,0n]});
for(let s=0;s<N;s++)for(let i=0;i<dim;i++){
 if(dstarD(v,s,i)!==16n*v[s][i]||sumStap(v,s,i)!==-10n*v[s][i])throw Error("transverse high mode");
 checks+=2;
}
for(let test=0;test<12000;test++){
 const a=rand(),b=rand(),c=rand(),g=[a,a,a,a,b,c], pow=x=>x*x;
 const sum=g.reduce((x,y)=>x+y), sumSq=g.map(pow).reduce((x,y)=>x+y), rhs=4n*pow(a-b)+4n*pow(a-c)+pow(b-c);
 let pair=0n;
 for(let i=0;i<g.length;i++)for(let j=i+1;j<g.length;j++)pair+=pow(g[i]-g[j]);
 if(pair!==rhs||6n*sumSq-pow(sum)!==pair)throw Error("staple variance");
 checks+=2;
}
// Exact roots of unity group algebra for the low transverse cochain. The
// normalized linearized anchor numerator is (4+Z+Z^-1)A_s.
for(const nn of [36,42,47,72]){
 const ei=i=>Array.from({length:nn},(_,k)=>k===((i%nn)+nn)%nn?1n:0n);
 for(let s=0;s<nn;s++){
  const [em,e,ep]=[ei(s-1),ei(s),ei(s+1)];
  const val=e.map((x,i)=>4n*x+em[i]+ep[i]);
  const loop=ei(s+1).map((x,i)=>x-ei(s-1)[i]);
  const shifted=val.map((x,i)=>val[(i+nn-1)%nn]-val[(i+1)%nn]);
  if(!val.every((x,i)=>x===6n*e[i]-(2n*e[i]-em[i]-ep[i])))throw Error("low mode multiplier");
  if(!shifted.every((x,i)=>x===4n*loop[i]+loop[(i+nn-1)%nn]+loop[(i+1)%nn]))throw Error("anchor overlap eigenrelation");
  checks+=2;
 }
}
console.log(checks+" exact link-staple, curvature, high-mode and anchor-variance comparisons");

let Dlin=0n, dSq=0n, Lsq=0n;
for(let s=0;s<N;s++)for(let i=0;i<dim;i++){
 const st=[];
 for(let j=0;j<dim;j++)if(j!==i){
  st.push(staple(a,s,i,j,1),staple(a,s,i,j,-1));
  if(j>i){const curl=d(a,s,i,j);dSq+=curl*curl;}
 }
 let Q=0n;
 for(let p=0;p<6;p++)for(let q=p+1;q<6;q++)Q+=(st[p]-st[q])**2n;
 Dlin+=Q; Lsq+=dstarD(a,s,i)**2n;
}
if(Dlin!==24n*dSq-Lsq||Dlin<8n*dSq||Dlin>24n*dSq)throw Error("native mismatch cochain energy");
console.log("native gauge-quotient mismatch verified: exact cochain energy and both bounds");
