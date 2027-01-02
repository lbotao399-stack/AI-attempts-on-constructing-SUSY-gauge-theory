// Exact wedge and cumulative support checks with signed integer coefficients.
let count=0;function eq(a,b){if(a!==b)throw Error(a+' != '+b);count++}
function view(t,H){let z=[0,0,0];for(let [s,q] of t)if((s&H)===s)for(let i=0;i<3;i++)z[i]+=q[i];return z;}
function wedge(x,y){return [x[0]*y[1]-x[1]*y[0],x[0]*y[2]-x[2]*y[0],x[1]*y[2]-x[2]*y[1]]}
for(let seed=0;seed<100;seed++)for(let K=0;K<8;K++){
let A=[],B=[];for(let s=0;s<8;s++){A.push([s,[((seed+s)%5)-2,((seed*3+s*2)%7)-3,((seed*5+s)%11)-5]]);B.push([s,[((seed+3*s)%7)-3,((seed*2+s)%5)-2,((seed*7+s*4)%13)-6]])}
let P=[];for(let [s,x]of A)for(let[t,y]of B)P.push([K|s|t,wedge(x,y)]);
for(let H=0;H<8;H++){let actual=view(P,H),want=(K&H)===K?wedge(view(A,H),view(B,H)):[0,0,0];for(let i=0;i<3;i++)eq(actual[i],want[i]);}
}
// same-type pairs always vanish, opposite labels not necessarily.
for(let b of [0,1])for(let a=-31;a<=31;a++)for(let c=-31;c<=31;c++){let soar=(x,y,z)=>x===y?0:z;eq(soar(b,b,a),0);eq(soar(b,1-b,c),c)}
console.log(count+' checks passed');