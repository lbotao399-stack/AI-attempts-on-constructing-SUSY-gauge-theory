import assert from 'node:assert/strict';
const cd=(a,b,N)=>Math.min(Math.abs(a-b),N-Math.abs(a-b));
const dist=(p,q,N)=>Math.max(cd(p[0],q[0],N),cd(p[1],q[1],N),cd(p[2],q[2],N),cd(p[3],q[3],N));
const mod=(a,N)=>(a%N+N)%N;
const unit=32768;
const dyad=d=>{let t=1; while(2*t<=d+1)t*=2;return unit/(t*t*t);};
const fixtures=[
 {N:12,R:2,L:3,A:[[0,0,0,0],[0,0,0,10],[0,2,2,0],[4,6,8,4]],B:[[2,0,0,0],[2,3,0,0],[6,6,8,4],[11,6,8,11]]},
 {N:24,R:2,L:12,A:[[0,22,23,23],[0,21,1,1],[0,0,0,0],[0,4,4,4],[0,12,12,12],[0,14,12,12],[0,20,20,20],[13,13,20,0],[12,12,12,0]],B:[[2,0,0,0],[2,12,12,12],[14,0,12,12],[14,12,0,0]]}
];
let checks=0, actualNear=0, seams=0, checkedFar=0, maxRadius=0;
for(const {N,R,L,A,B} of fixtures){
 const verify=x=>{checks++;assert.ok(x);};
 for(let i=0;i<A.length;i++)for(let j=0;j<i;j++)verify(dist(A[i],A[j],N)>=R);
 for(let i=0;i<B.length;i++)for(let j=0;j<i;j++)verify(dist(B[i],B[j],N)>=L);
 verify(Number.isSafeInteger(N**4*unit**2));
 const pn=B.map(()=>0);
 const samples=A.map(()=>new Float64Array(N**4));
 let sidx=0;
 for(let t=0;t<N;t++)for(let x=0;x<N;x++)for(let y=0;y<N;y++)for(let z=0;z<N;z++,sidx++){
   const p=[t,x,y,z];
   for(let i=0;i<A.length;i++){
      const d=dist(A[i],p,N);
      samples[i][sidx]=(4*d>=L)?dyad(d):0;
   }
 }
 for(const a of A)verify(a[0]===0 || mod(a[0]-a[1]+(N===12?2:0),N)===0);
 const far=A.map(a=>B.map((b,j)=>{
   const d=dist(a,b,N), k=dyad(d);
   verify(k*(1+d)**3>=unit && k*(1+d)**3<8*unit);
   verify(d>=R);
   if(3*d<L){pn[j]+=k*k;actualNear++;}
   return 3*d>=L?k:0;
 }));
 for(const a of A)verify(B.filter(b=>3*dist(a,b,N)<L).length<=1);
 for(const s of pn)verify(BigInt(s)*BigInt(R)**6n<=512n*BigInt(unit)**2n);
 const h=Math.floor(L/12), volume=(2*h+1)**4;
 maxRadius=Math.max(maxRadius,h);
 const balls=B.map(b=>{const out=[];
 for(let i=-h;i<=h;i++)for(let j=-h;j<=h;j++)for(let k=-h;k<=h;k++)for(let l=-h;l<=h;l++){
    const z=[mod(b[0]+i,N),mod(b[1]+j,N),mod(b[2]+k,N),mod(b[3]+l,N)];
    verify(dist(z,b,N)<=h);
    if(Math.max(...z.map((v,k)=>Math.abs(v-b[k])))>h)seams++;
    out.push(z);
 }
 return out;
 });
 verify(new Set(balls.flat().map(z=>z.join(','))).size===volume*B.length);
 for(let i=0;i<A.length;i++)for(let j=0;j<=i;j++){
   const a=A[i],aa=A[j], d=dist(a,aa,N);
   let fromCenters=0, fromBalls=0, fullSum=0;
   for(let b=0;b<B.length;b++)if(far[i][b]&&far[j][b]){
     fromCenters+=far[i][b]*far[j][b];
     for(const z of balls[b]){
       const dz=dist(a,z,N),dzz=dist(aa,z,N);
       verify(4*dz>=L && 4*dzz>=L);
       fromBalls+=dyad(dz)*dyad(dzz);
     }
   }
   if(!fromCenters)continue;
   checkedFar++;
   for(let k=0;k<sidx;k++)fullSum+=samples[i][k]*samples[j][k];
   verify(Number.isSafeInteger(fullSum));
   verify(volume*fromCenters<=64*fromBalls);
   verify(fromBalls<=fullSum);
   verify(BigInt(fullSum)*BigInt(L+d)**2n<=32768n*BigInt(unit)**2n);
 }
}
assert.ok(actualNear>0 && checkedFar>0 && seams>0 && maxRadius>0);
console.log(JSON.stringify({checks,actualNear,checkedFar,seams,maxRadius}));
