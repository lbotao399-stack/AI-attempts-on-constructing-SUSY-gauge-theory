
const dim=4, I=new Float64Array(32);for(let i=0;i<4;i++)I[2*(5*i)]=1;
const z=()=>new Float64Array(32);
function add(a,b){let c=z();for(let i=0;i<32;i++)c[i]=a[i]+b[i];return c}
function sub(a,b){let c=z();for(let i=0;i<32;i++)c[i]=a[i]-b[i];return c}
function sc(a,r,i=0){let c=z();for(let j=0;j<32;j+=2){c[j]=a[j]*r-a[j+1]*i;c[j+1]=a[j]*i+a[j+1]*r}return c}
function mul(a,b){let c=z();for(let i=0;i<4;i++)for(let k=0;k<4;k++){let l=2*(4*i+k),ar=a[l],ai=a[l+1];if(ar||ai)for(let j=0;j<4;j++){let m=2*(4*k+j),n=2*(4*i+j);c[n]+=ar*b[m]-ai*b[m+1];c[n+1]+=ar*b[m+1]+ai*b[m]}}return c}
function tr(a){let r=0,i=0;for(let j=0;j<4;j++){r+=a[10*j];i+=a[10*j+1]}return [r,i]}
const paul=[[[0,0],[1,0],[1,0],[0,0]],[[0,0],[0,-1],[0,1],[0,0]],[[1,0],[0,0],[0,0],[-1,0]],[[1,0],[0,0],[0,0],[1,0]]];
let gamma=[];for(let d=0;d<4;d++){let a=z();for(let i=0;i<2;i++)for(let j=0;j<2;j++){let [r,s]=paul[d][2*i+j],u=2*(i*4+j+2),v=2*((i+2)*4+j);if(d<3){a[u]=s;a[u+1]=-r;a[v]=-s;a[v+1]=r}else{a[u]=r;a[u+1]=s;a[v]=r;a[v+1]=s}}gamma.push(a)}
let ch=z();for(let i=0;i<4;i++)ch[10*i]=i<2?1:-1;
const vp=(p,k)=>p.map((x,i)=>x+k[i]), sm=(p,s)=>p.map(x=>x*s);
function spec(p){let w=3-p.reduce((s,x)=>s+Math.cos(x),0),sn=p.map(Math.sin),E=Math.sqrt(w*w+sn.reduce((s,x)=>s+x*x,0));let A=sc(I,w);for(let i=0;i<4;i++)A=add(A,sc(gamma[i],0,sn[i]));let sig=sc(mul(ch,A),1/E),P=[sc(sub(I,sig),.5),sc(add(I,sig),.5)],D=sc(add(I,mul(ch,sig)),.5);return {w,sn,E,P,D}}
function invD(p){let {w,sn,E}=spec(p),a=.5*(1+w/E),b=.5/E,den=a*a+b*b*sn.reduce((s,x)=>s+x*x,0);let q=sc(I,a/den);for(let i=0;i<4;i++)q=add(q,sc(gamma[i],0,-b*sn[i]/den));return q}
function H1s(p,k,mu){let t=p[mu]+k[mu]/2;return mul(ch,add(sc(gamma[mu],Math.cos(t)),sc(I,0,-Math.sin(t))))}
function D1(p,k,mu){let u=spec(vp(p,k)),v=spec(p),a=H1s(p,k,mu);return sc(mul(ch,add(mul(mul(u.P[0],a),v.P[1]),mul(mul(u.P[1],a),v.P[0]))),1/(u.E+v.E))}
function D2ord(p,k,l,mu,nu){let es=[spec(vp(vp(p,k),l)),spec(vp(p,l)),spec(p)],a=H1s(vp(p,l),k,mu),b=H1s(p,l,nu),Y=z();for(let r=0;r<2;r++)for(let s=0;s<2;s++)for(let t=0;t<2;t++){if(r===s&&s===t)continue;let q=[r,s,t],minor=r+s+t===1?1:0,j=q.indexOf(minor),oo=[0,1,2].filter(n=>n!==j),xx=q.map((x,n)=>(2*x-1)*es[n].E);let dd=2*(2*minor-1)/((xx[j]-xx[oo[0]])*(xx[j]-xx[oo[1]]));Y=add(Y,sc(mul(mul(mul(mul(es[0].P[r],a),es[1].P[s]),b),es[2].P[t]),dd))}return sc(mul(ch,Y),.5)}
function D2(p,k,l,mu,nu){return add(D2ord(p,k,l,mu,nu),D2ord(p,l,k,nu,mu))}
function G1(p,k,nu){return sc(mul(mul(invD(vp(p,k)),D1(p,k,nu)),invD(p)),-1)}
function deriv(fn,p,r,h){let a=p.slice(),b=p.slice();a[r]+=h;b[r]-=h;return sc(sub(fn(a),fn(b)),1/(2*h))}
const rho=0,mu=1,ks=2,nu=3;
function T(p,k,h){let q=sm(k,-1),a=deriv(v=>G1(v,k,nu),vp(p,q),rho,h),b=D1(p,q,mu),g=deriv(invD,p,rho,h),d=D2(p,q,k,mu,nu),u=tr(mul(mul(a,ch),b)),v=tr(mul(mul(g,ch),d));return [u[0],u[1],v[0],v[1]]}
function calc(n,h=1e-4,eps=1e-3){let kp=[0,0,eps,0],km=sm(kp,-1),sum=[0,0,0,0];let grid=Array.from({length:n},(_,i)=>2*Math.PI*(i+.5)/n-Math.PI);for(let a of grid)for(let b of grid)for(let c of grid)for(let d of grid){let p=[a,b,c,d],u=T(p,kp,h),v=T(p,km,h);for(let i=0;i<4;i++)sum[i]+=(u[i]-v[i])/(4*eps*n**4)}return sum}

for(let n of [4,6,8,10,12]){let s=calc(n);console.log(n,s,s[0]+s[2],s[1]+s[3])}
