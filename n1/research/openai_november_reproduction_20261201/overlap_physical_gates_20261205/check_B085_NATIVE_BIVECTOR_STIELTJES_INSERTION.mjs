// Finite-field exact replay of the native Clifford/Stieltjes resolvent identities.
// These test the noncommutative identities, not norm bounds or physical integration.
let p=1009, ct=0, fixtures=0;const ck=b=>{if(!b)throw Error("failed "+ct);ct++};
const mod=x=>((x%p)+p)%p, id=Array.from({length:16},(_,i)=>i===0?1:0);
const bc=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
const sign=(a,b)=>{let v=0;for(let i=0;i<4;i++)if((a>>i)&1)v+=bc(b&((1<<i)-1));return v&1?-1:1;};
const signs=Array.from({length:16},(_,a)=>Array.from({length:16},(_,b)=>sign(a,b)));
const add=(a,b)=>a.map((x,i)=>mod(x+b[i])),sc=(a,k)=>a.map(x=>mod(x*k)),sub=(a,b)=>add(a,sc(b,-1));
const eq=(a,b)=>a.forEach((x,i)=>ck(x===b[i]));
const mul=(a,b)=>{const c=Array(16).fill(0);for(let i=0;i<16;i++)if(a[i])for(let j=0;j<16;j++)if(b[j])c[i^j]+=signs[i][j]*a[i]*b[j];return c.map(mod)};
const P=(a,g)=>a.map((x,i)=>bc(i)===g?x:0), parity=(a,s)=>a.map((x,i)=>(bc(i)%2===s?x:0));
const mv=(...a)=>a.reduce(mul), inverse=x=>{let r=1,e=p-2;while(e){if(e&1)r=mod(r*x);x=mod(x*x);e>>=1;}return r;};
const inv=a=>{
 const cols=id.map((_,i)=>{let b=Array(16).fill(0);b[i]=1;return mul(a,b)});
 const m=id.map((x,i)=>[...cols.map(v=>v[i]),x]);
 for(let j=0;j<16;j++){let h=j;while(h<16&&!m[h][j])h++;if(h===16)return null;
 [m[j],m[h]]=[m[h],m[j]];const u=inverse(m[j][j]);m[j]=m[j].map(x=>mod(x*u));
 for(let i=0;i<16;i++)if(i!==j){const k=m[i][j];m[i]=m[i].map((x,l)=>mod(x-k*m[j][l]));}}
 const t=m.map(v=>v[16]);eq(mul(a,t),id);eq(mul(t,a),id);return t;};
for(const pp of [1009,1013]){p=pp;for(let s=1;s<=150;s++){
 const half=inverse(2), g=id.map((_,i)=>mod((s+1)*(i+5)**2+7*s*i+123)), q=id.map((_,i)=>mod((s+3)*(i+1)**3+21*i+99));
 const a=sc(id,24+s),c=P(g,2),o=parity(sub(g,c),1),e=add(a,c), qp=parity(q,0), qm=parity(q,1);
 const make=(v,t)=>inv(add(v,sc(id,t)));
 let r=make(e,11), rp=make(e,31), x=make(add(e,o),11),y=make(sub(e,o),11),xp=make(add(e,o),31),yp=make(sub(e,o),31),z=make(a,11),zp=make(a,31);
 if([r,rp,x,y,xp,yp,z,zp].some(a=>!a))continue;fixtures++;
 const dx=sub(x,r),dy=sub(y,r),dxp=sub(xp,rp),dyp=sub(yp,rp);
 eq(dx,sc(mv(x,o,r),-1));eq(dy,mv(y,o,r));
 eq(sub(x,y),sc(mv(x,o,y),-2));eq(sub(xp,yp),sc(mv(xp,o,yp),-2));
 const m=sc(add(dx,dy),half),mp=sc(add(dxp,dyp),half);
 eq(m,sc(mv(r,o,add(x,y),o,r),half));eq(mp,sc(mv(rp,o,add(xp,yp),o,rp),half));
 const lhs=P(mv(x,q,xp),2);
 const intrinsic=mv(z,P(q,2),zp);
 const cubic=add(sc(mv(r,c,z,qp,rp),-1),sc(mv(z,qp,rp,c,zp),-1));
 const oddeven=add(add(mv(m,qp,rp),mv(r,qp,mp)),sc(add(mv(dx,qp,dxp),mv(dy,qp,dyp)),half));
 const odd=add(sc(mv(x,o,y,qm,xp),-1),sc(mv(y,qm,xp,o,yp),-1));
 eq(lhs,add(intrinsic,P(add(add(cubic,oddeven),odd),2)));
 }}ck(fixtures>=285);
console.log(ct+" exact checks; "+fixtures+" noncommuting two-node Clifford fixtures");
