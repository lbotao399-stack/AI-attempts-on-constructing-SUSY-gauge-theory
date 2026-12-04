const tr=A=>A.reduce((s,row,i)=>s+row[i],0n);
const mul=(A,B)=>A.map(row=>B[0].map((_,j)=>row.reduce((s,x,k)=>s+x*B[k][j],0n)));
const tp=A=>A[0].map((_,i)=>A.map(row=>row[i]));
const pow=(l,t)=>l.map((x,i)=>l.map((_,j)=>i===j?x**BigInt(t):0n));
const dot=(A,B)=>A.flat().reduce((a,b,i)=>a+b*B.flat()[i],0n);
let checks=0;
for(let n of [12,15,18,36,39,42,48])for(let parity=0;parity<2;parity++)for(let k=0;k<=2;k++){
 const Nt=n+k, t=n/3+(parity?k:0), a=Nt-t-2, b=t-2;
 if(a!==n-n/3-2+(parity?0:k)||b!==n/3-2+(parity?k:0)||a+b+4!==Nt)throw Error('arc balance');checks++;
 const origin=2,sink=origin+t,seam=Nt-1;
 if(!(0<origin-1&&origin+1<sink-1&&sink+1<seam))throw Error('guard');checks++;
 const ext=[Nt,n,n,n], S=[1,Nt,Nt*n,Nt*n*n];
 for(let axis=0;axis<4;axis++)for(let at of [0,1,ext[axis]-2,ext[axis]-1]){
  let x=[2,4,5,6];x[axis]=at;
  const idx=x.reduce((s,z,a)=>s+z*S[a],0);
  for(let dir of [-1,1]){
   const nxt=(at+dir+ext[axis])%ext[axis],delta=(nxt-at)*S[axis];
   if(!((idx+delta>=0)&&(idx+delta<ext.reduce((a,b)=>a*b,1))&&Math.floor((idx+delta)/S[axis])%ext[axis]===nxt))throw Error('mixed-radix neighbor');
   const ap=axis===0&&Math.abs(nxt-at)>1;
   if(ap!==(axis===0&&((at===0&&dir<0)||(at===ext[0]-1&&dir>0))))throw Error('AP boundary');checks+=2;
  }
 }
}
for(let f=0;f<512;f++){
 const l=[1n,2n,3n], a=3+f%4,b=3+(f>>2)%4;
 const B=[0,1].map(R=>Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>BigInt((f*31+R*11+i*7+j*13)%19-9))));
 for(let j=0;j<3;j++)for(let x=0;x<2;x++)for(let y=0;y<2;y++){
  const direct=tr([pow(l,a+j),tp(B[x]),pow(l,b),B[y]].reduce(mul));
  const X=B[x].map((row,v)=>row.map((q,u)=>q*l[u]**BigInt(a+j)*l[v]**BigInt(b)));
  if(dot(X,B[y])!==direct)throw Error('absolute leg');
  const fwd=tr([pow(l,a+j-1),tp(B[x]),pow(l,b+1),B[y]].reduce(mul));
  const rev=tr([pow(l,a+j+1),tp(B[x]),pow(l,b-1),B[y]].reduce(mul));
  const cov=X.map((row,v)=>row.map((q,u)=>q/(l[v]*l[u])*(l[v]*l[v]-l[u]*l[u])));
  if(dot(cov,B[y])!==fwd-rev)throw Error('Ward stencil');checks+=2;
 }
}
console.log(checks+' exact rectangular indexing, AP seam, absolute-leg and Ward-stencil checks');
