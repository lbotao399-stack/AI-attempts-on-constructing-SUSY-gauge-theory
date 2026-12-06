// Q8 finite replay for the exact reserve projection and ordered quaternion contraction.
// It does not test Peter–Weyl summability on SU(2), which is proved in the note.
const q=Array.from({length:8},(_,a)=>Array.from({length:4},(_,j)=>j===a%4?(a<4?1n:-1n):0n));
const zz=()=>[0n,0n,0n,0n], norm=a=>a.reduce((s,x)=>s+x*x,0n), plus=(a,b)=>a.map((x,j)=>x+b[j]), scale=(a,b)=>a.map(x=>b*x);
const mul=(a,b)=>[
a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]];
const pc=n=>{let r=0;while(n){n &= n-1;r++}return r;}, bit=(x,i)=>(x>>i)&1;
let nTest=0;const T=x=>{if(!x)throw Error("check "+nTest);nTest++};
for(let s=0;s<48;s++){
 const n=7, all=(1<<n)-1, p=Array.from({length:n},(_,i)=>[1n+BigInt((s+3*i)%6),1n+BigInt((2*s+4*i)%7)]), S=p.map(a=>a[0]+a[1]), den=S.reduce((x,y)=>x*y,1n);
 const reps=p.map((_,i)=>[q[(i+2*s)%8],q[(3*i+s+1)%8]]), avg=p.map((w,i)=>plus(scale(reps[i][0],w[0]),scale(reps[i][1],w[1])));
 const pts=Array.from({length:1<<n},(_,x)=>({x,w:p.reduce((a,v,i)=>a*v[bit(x,i)],1n), h:BigInt((x*x+11*s+(s+1)*x+3*(x>>3)*x)%107)}));
 // Every h, projected value, and ANOVA component is an integer times 1/den.
 const pp=(a,i)=>a.map((_,x)=>(p[i][0]*a[x&~(1<<i)]+p[i][1]*a[x|(1<<i)])/S[i]);
 const norm2=a=>pts.reduce((z,o)=>z+o.w*a[o.x]**2n,0n), H=pts.map(o=>o.h*den);
 const J=p.map((_,i)=>{const v=pp(H,i);return norm2(H.map((x,j)=>x-v[j]));});
 const inds=p.map((_,i)=>i).sort((a,b)=>J[a]<J[b]?-1:J[a]>J[b]?1:0).slice(0,4), R=inds.reduce((x,i)=>x|(1<<i),0);
 let sub=[];
 for(let m=0;m<=all;m++){let a=H;for(let i=0;i<n;i++){const v=pp(a,i);a=bit(m,i)?a.map((u,x)=>u-v[x]):v;}sub[m]=a;}
 pts.forEach(({x})=>T(sub.reduce((a,v)=>a+v[x],0n)===H[x]));
 T(7n*inds.reduce((v,i)=>v+J[i],0n)<=4n*J.reduce((v,w)=>v+w,0n));
 for(let k=0;k<=3;k++){
 const h=pts.map(({x})=>sub.reduce((a,v,m)=>m&R||pc(m)>k?a:a+v[x],0n));
 const residual=norm2(H.map((v,x)=>v-h[x])), total=norm2(H), mass=norm2(h);
 const tau=sub.reduce((a,v,m)=>pc(m)>k?a+norm2(v):a,0n);
 T(total===mass+residual);T(residual<=tau+inds.reduce((v,i)=>v+J[i],0n));
 const dR=inds.reduce((v,i)=>v*S[i],1n);
 let ft=zz(), reduced=zz();
 for(const {x,w} of pts){
 const pure=reps.reduce((a,v,i)=>mul(a,v[bit(x,i)]),q[0]);
 ft=plus(ft,scale(pure,w*h[x]**2n));
 if(!(x&R)){
 const ordered=reps.reduce((a,v,i)=>mul(a,bit(R,i)?avg[i]:v[bit(x,i)]),q[0]);
 const wu=p.reduce((a,w0,i)=>bit(R,i)?a:a*w0[bit(x,i)],1n);
 reduced=plus(reduced,scale(ordered,wu*h[x]**2n));
 }
 }
 ft.forEach((v,i)=>T(v===reduced[i]));
 const productNum=S.reduce((a,z,i)=>a*(bit(R,i)?norm(avg[i]):61n*z*z+3n*norm(avg[i])),1n);
 const productDen=64n**3n*den*den;
 T(productDen*norm(ft)<=16n**BigInt(k)*mass*mass*productNum);
 }
}
console.log(nTest+" exact checks for ordered reserve projection and Fourier coefficients");
