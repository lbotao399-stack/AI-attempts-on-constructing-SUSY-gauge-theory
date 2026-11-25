// Split-transporter contribution in D1 O1 Y0. Exact 4^3 x 6 replay.
const O=[1n,0n],J=[0n,1n],Z=[0n,0n];
const add=([a,b],[c,d])=>[a+c,b+d], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const sc=(a,b)=>a.map(x=>x*b), sub=(a,b)=>add(a,sc(b,-1n));
const pow=[O,J,[-1n,0n],[0n,-1n]], phase=x=>pow[(x%4+4)%4];
const c4=[2n,1n,0n,1n],c6=[4n,3n,1n,0n,1n,3n], N=720720n;
const dot=(a,b)=>a.reduce((s,x,j)=>s+x*b[j],0), dv=(a,b)=>a.map((x,j)=>x-b[j]);
const unit=j=>[0,0,0].map((_,i)=>i===j?1:0);
const av=(a,b)=>a.map((x,j)=>x+b[j]);
function Green(mu,s){
  let out=Z;
  for(let u=0;u<4;u++)for(let v=0;v<4;v++)for(let w=0;w<4;w++)for(let t=0;t<6;t++){
    const den=BigInt([u,v,w].reduce((r,k)=>r+[0,2,4,2][k],0)+[0,1,3,4,3,1][t]);
    if(!den)continue;
    const b=mu===0
      ? sc(mul([0n,-1n],add(O,phase(-u))),c4[v]*phase(w)[1]*c6[t])
      : sc(mul(mul(J,add(O,phase(-w))),[phase(u)[1]*c4[v],phase(v)[1]*c4[u]]),c6[t]);
    out=add(out,sc(mul(phase(dot([u,v,w],s)),b),N/den));
  }
  return out; // denominator 384*16*N
}
const den=384n*16n*N;
const x=[0,0,0],y=[1,0,1];
function evaluate(k,path){
  let z=x,total=Z;
  for(const mu of path){
    const t=av(z,unit(mu)), phaseDiff=sub(phase(dot(k,t)),phase(dot(k,z)));
    if(phaseDiff.some(Boolean)){
      const paired=sub(mul(phase(x[0]),Green(mu,dv(y,z))),mul(phase(y[0]),Green(mu,dv(x,z))));
      total=add(total,mul(mul(mu===0?[0n,-1n]:[-1n,0n],phaseDiff),paired));
    }
    z=t;
  }
  return total; // denominator 24 * den
}
const cases=[[[0,0,1],[0,2],[-1751n,-1751n],2903040n],
             [[0,0,1],[2,0],[-1751n,1751n],2903040n],
             [[1,0,1],[0,2],[1751n,0n],1451520n],
             [[1,0,1],[2,0],[-1751n,0n],1451520n]];
for(const [k,path,n,d] of cases){
  if(!evaluate(k,path).every((c,i)=>c*d===n[i]*24n*den))throw Error("path fixture");
}
console.log("Four exact bent-path fixtures passed");
