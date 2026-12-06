const P=1009,mod=x=>((x%P)+P)%P;
const inv=x=>{for(let j=1;j<P;j++)if(mod(x*j)===1)return j;throw Error('not invertible')};
const bit=j=>1<<j;
function test(n,t){
 const N=1<<n, z=()=>new Int32Array(N),one=z();one[0]=1;
 const s=t+2,K=mod(-inv(s));
 const prod=(a,b)=>{const c=z();for(let i=0;i<N;i++)if(a[i])for(let j=0;j<N;j++)if(b[j]&&!(i&j)){
 let e=1;for(let k=0;k<n;k++)if(j&bit(k))for(let l=k+1;l<n;l++)if(i&bit(l))e=-e;
 c[i|j]=mod(c[i|j]+e*a[i]*b[j]);}return c;};
 let G=one;for(let j=0;j<n;j+=2){const g=one.slice();g[bit(j)|bit(j+1)]=mod(-s);G=prod(G,g);}
 let norm=inv(G[N-1]), a=[];
 for(let i=0;i<n;i++){const u=z();for(let j=0;j<n;j++)u[bit(j)]=mod((i===j?4:0)+((43*i+159*j+t*(i+1)*(j+3)+17*i*i*j)%(19+i+j)));a.push(u);}
 if(t%5===0)a[3]=a[0].slice();
 const C=(i,j)=>{let d=0;for(let m=0;m<n;m+=2)d+=a[i][bit(m)]*a[j][bit(m+1)]-a[i][bit(m+1)]*a[j][bit(m)];return mod(K*mod(d));};
 const pf=ls=>!ls.length?1:ls.length%2?0:mod(ls.slice(1).reduce((r,j,k)=>r+(-1)**k*C(ls[0],j)*pf(ls.slice(1).filter(x=>x!==j)),0));
 let count=0;
 for(let m=0;m<N;m++){
 const inds=Array.from({length:n},(_,j)=>j).filter(j=>m&bit(j));
 const A=inds.map(j=>a[j]).reduce(prod,one);
 if(mod(norm*prod(G,A)[N-1])!==pf(inds))throw Error([n,t,m]);count++;
 }
 return count;
}
let count=0;for(const n of [4,6,8])for(let t=0;t<28;t++)count+=test(n,t);
console.log(count);
